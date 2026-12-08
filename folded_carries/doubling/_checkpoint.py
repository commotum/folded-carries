"""Atomic, single-writer checkpoints for the native compact block stream."""

import ctypes as C
import fcntl
import hashlib
import json
import os
from contextlib import ExitStack
from pathlib import Path
import sys


CheckpointIO = C.CFUNCTYPE(C.c_int, C.c_uint, C.c_uint, C.c_void_p, C.c_size_t)


class LevelCheckpoint:
    """Publish header, records and SHA-256 trailer as a single generation."""

    def __init__(self, directory, n, p, t, a, y, signed, plan):
        self.directory = Path(directory)
        self.path = self.directory / "welch-level.chk"
        self.tmp = self.directory / "welch-level.chk.tmp"
        self.levels = plan.levels
        self.identity = dict(format_version=2, n=n, p=p, t=t,
                             a_sha256=hashlib.sha256(a).hexdigest(),
                             y_sha256=hashlib.sha256(y).hexdigest(),
                             mode="signed" if signed else "support",
                             byteorder=sys.byteorder, chain_len=len(self.levels),
                             plan_sha256=hashlib.sha256(plan.words).hexdigest())
        self.resume_idx = -1
        self.failure = None
        self.stream = None
        self.digest = None
        self.callback = CheckpointIO(self._transfer)

    def _metadata(self, idx):
        length, slots, _ = self.levels[idx]
        return dict(self.identity, level_idx=idx, length=length, slots=slots)

    def __enter__(self):
        self.resources = ExitStack()
        try:
            self.directory.mkdir(parents=True, exist_ok=True)
            lock = self.resources.enter_context((self.directory / "welch-level.lock").open("a+b"))
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise RuntimeError("checkpoint directory already in use") from exc
            self.dir_fd = os.open(self.directory, os.O_RDONLY | os.O_DIRECTORY)
            self.resources.callback(os.close, self.dir_fd)
            self.resources.callback(self._close_stream)
            # Only a process holding the lock can publish. A leftover temporary
            # belongs to a writer interrupted before the atomic replacement.
            self.tmp.unlink(missing_ok=True)
            try:
                self.stream = self.path.open("rb", buffering=0)
            except FileNotFoundError:
                return self
            header = self.stream.readline(4097)
            if len(header) > 4096 or not header.endswith(b"\n"):
                raise ValueError("invalid checkpoint header")
            try:
                meta = json.loads(header)
                idx = meta["level_idx"]
                if type(idx) is not int or not 0 <= idx < len(self.levels):
                    raise ValueError("checkpoint level outside schedule")
                if meta != self._metadata(idx):
                    raise ValueError("checkpoint does not match inputs, mode or plan")
            except (KeyError, TypeError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                raise ValueError("invalid checkpoint metadata") from exc
            self.digest = hashlib.sha256(header)
            self.resume_idx = idx
            return self
        except BaseException:
            self.resources.close()
            self.callback = None
            raise

    def _close_stream(self):
        if self.stream is not None:
            self.stream.close()
            self.stream = None

    def __exit__(self, *exc):
        try:
            self._close_stream()
            self.tmp.unlink(missing_ok=True)
        finally:
            self.resources.close()
            self.callback = None

    def _write(self, view):
        while view:
            written = self.stream.write(view)
            if not written:
                raise OSError("short checkpoint write")
            view = view[written:]

    def _drop_pages(self):
        # A checkpoint can exceed 10 GB. Its clean pages are expendable
        # during the next level. Some parallel filesystems ignore this hint.
        if hasattr(os, "posix_fadvise") and self.stream.tell() >= 1 << 20:
            try:
                os.posix_fadvise(self.stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            except OSError:
                pass

    def _transfer(self, event, level, pointer, size):
        try:
            if event in (0, 1):
                # This memoryview borrows the C++ vector until the callback
                # returns. FileIO and hashlib both accept its buffer directly.
                view = memoryview((C.c_ubyte * size).from_address(pointer)).cast("B")
                if event == 0:
                    tail = view
                    while tail:
                        count = self.stream.readinto(tail)
                        if not count:
                            raise ValueError("truncated checkpoint payload")
                        tail = tail[count:]
                else:
                    self._write(view)
                self.digest.update(view)
            elif event == 2:
                header = (json.dumps(self._metadata(level), sort_keys=True) + "\n").encode("ascii")
                self.stream = self.tmp.open("xb", buffering=0)
                self._write(memoryview(header))
                self.digest = hashlib.sha256(header)
            elif event == 3:
                if self.stream.read(33) != self.digest.digest():
                    raise ValueError("invalid checkpoint digest or trailing data")
                self._drop_pages()
                self._close_stream()
            elif event == 4:
                self._write(memoryview(self.digest.digest()))
                os.fsync(self.stream.fileno())
                self._drop_pages()
                self._close_stream()
                os.replace(self.tmp, self.path)
                os.fsync(self.dir_fd)
            else:
                raise RuntimeError("unknown checkpoint I/O event")
            return 0
        except BaseException as exc:
            # ctypes cannot propagate exceptions through a C function pointer.
            self.failure = exc
            return -1

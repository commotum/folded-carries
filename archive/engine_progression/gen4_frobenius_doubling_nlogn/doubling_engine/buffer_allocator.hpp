#pragma once
#include <cstddef>
#include <limits>
#include <memory>
#include <new>
#ifdef __linux__
#include <sys/mman.h>
#endif

namespace wd {
// Large, short-lived coordinate and spectrum buffers must leave the worker's
// address space when their owning level ends, even if malloc uses many arenas.
template<class T> struct BufferAllocator {
    using value_type = T;
    BufferAllocator() noexcept = default;
    template<class U> BufferAllocator(const BufferAllocator<U>&) noexcept {}

    T* allocate(std::size_t count) {
        if (count > std::numeric_limits<std::size_t>::max() / sizeof(T))
            throw std::bad_array_new_length();
#ifdef __linux__
        const std::size_t bytes = count * sizeof(T);
        if (bytes >= (std::size_t(1) << 20)) {
            void* p = ::mmap(nullptr, bytes, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) throw std::bad_alloc();
            return static_cast<T*>(p);
        }
#endif
        return std::allocator<T>().allocate(count);
    }
    void deallocate(T* ptr, std::size_t count) noexcept {
#ifdef __linux__
        const std::size_t bytes = count * sizeof(T);
        if (bytes >= (std::size_t(1) << 20)) {
            ::munmap(ptr, bytes);
            return;
        }
#endif
        std::allocator<T>().deallocate(ptr, count);
    }
};

template<class T, class U>
bool operator==(const BufferAllocator<T>&, const BufferAllocator<U>&) noexcept { return true; }
template<class T, class U>
bool operator!=(const BufferAllocator<T>&, const BufferAllocator<U>&) noexcept { return false; }
}

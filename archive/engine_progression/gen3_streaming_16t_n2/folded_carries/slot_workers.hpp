// A query owns its workers and their scratch until its last slot has completed.
#ifndef FOLDED_CARRIES_SLOT_WORKERS_HPP
#define FOLDED_CARRIES_SLOT_WORKERS_HPP
#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstddef>
#include <exception>
#include <functional>
#include <mutex>
#include <thread>
#include <stdexcept>
#include <vector>

namespace fc_contract {
class SlotWorkers {
    using Size = std::size_t;
    std::mutex mutex;
    std::condition_variable ready, done;
    std::vector<std::thread> workers;
    std::function<void(Size, Size)> job;
    std::atomic<Size> next{0};
    Size count = 0, generation = 0, pending = 0;
    bool stopping = false;
    std::exception_ptr error;

    void execute(Size worker) {
        try {
            for (;;) {
                const Size i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= count) break;
                job(worker, i);
            }
        } catch (...) {
            std::lock_guard<std::mutex> lock(mutex);
            if (!error) error = std::current_exception();
            next.store(count, std::memory_order_relaxed);
        }
    }

    void loop(Size worker) {
        Size seen = 0;
        std::unique_lock<std::mutex> lock(mutex);
        for (;;) {
            ready.wait(lock, [&]{ return stopping || generation != seen; });
            if (stopping) return;
            seen = generation;
            lock.unlock();
            execute(worker);
            lock.lock();
            if (!--pending) done.notify_one();
        }
    }

    void stop() {
        {
            std::lock_guard<std::mutex> lock(mutex);
            stopping = true;
        }
        ready.notify_all();
        for (auto& worker : workers) worker.join();
    }

public:
    SlotWorkers(int requested, Size tasks) {
        if (requested < 1) throw std::invalid_argument("threads must be positive");
        try {
            for (Size k = 1; k < std::min(Size(requested), tasks); ++k)
                workers.emplace_back([this, k]{ loop(k); });
        } catch (...) { stop(); throw; }
    }
    ~SlotWorkers() { stop(); }
    Size size() const { return workers.size() + 1; }

    template<class F> void run(Size tasks, F&& f) {
        if (workers.empty()) {
            for (Size i = 0; i < tasks; ++i) f(0, i);
            return;
        }
        {
            std::lock_guard<std::mutex> lock(mutex);
            count = tasks;
            next.store(0, std::memory_order_relaxed);
            job = f;
            pending = workers.size();
            ++generation;
        }
        ready.notify_all();
        execute(0);
        std::unique_lock<std::mutex> lock(mutex);
        done.wait(lock, [&]{ return !pending; });
        job = nullptr;
        if (error) std::rethrow_exception(error);
    }
};
}
#endif

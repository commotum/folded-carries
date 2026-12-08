#pragma once
#include "ring.hpp"

#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace wd {

// A synchronous stream callback. Only the evaluation's calling thread enters
// Python. Payloads point directly into compact vectors and never into spectra.
using CheckpointIO = int (*)(unsigned, unsigned, void*, size_t);
struct Checkpoint {
    int resume_idx;
    CheckpointIO io;
    enum Event : unsigned { read_bytes, write_bytes, begin_write, end_read, end_write };
    void transfer(Event op, unsigned level, void* data = nullptr, size_t size = 0) const {
        if (io(op, level, data, size))
            throw std::runtime_error("checkpoint I/O failed");
    }
    void write(unsigned level, const std::vector<Elem>& values) const {
        transfer(begin_write, level);
        std::unordered_map<const void*, uint32_t> seen;
        std::vector<uint8_t> tags(values.size());
        std::vector<uint32_t> aliases;
        for (size_t j = 0; j < values.size(); ++j) {
            const auto& e = values[j];
            if (e.is_scalar()) {
                tags[j] = e.scalar;
            } else {
                auto found = seen.emplace(e.identity(), static_cast<uint32_t>(j));
                tags[j] = found.second ? (e.binary ? 8 : 9) : 10;
                if (!found.second) aliases.push_back(found.first->second);
            }
        }
        transfer(write_bytes, level, tags.data(), tags.size());
        if (!aliases.empty())
            transfer(write_bytes, level, aliases.data(), aliases.size() * sizeof(uint32_t));
        for (size_t j = 0; j < values.size(); ++j) {
            const auto& e = values[j];
            if (tags[j] == 8) transfer(write_bytes, level, e.binary->data(),
                                       e.binary->size() * sizeof(uint64_t));
            if (tags[j] == 9) transfer(write_bytes, level, e.data->data(), e.data->size());
        }
        transfer(end_write, level);
    }
    std::vector<Elem> read(unsigned level, size_t count, uint32_t n, unsigned mask) const {
        std::vector<Elem> values(count);
        std::vector<uint8_t> tags(count);
        transfer(read_bytes, level, tags.data(), tags.size());
        std::vector<uint32_t> aliases(std::count(tags.begin(), tags.end(), uint8_t(10)));
        if (!aliases.empty())
            transfer(read_bytes, level, aliases.data(), aliases.size() * sizeof(uint32_t));
        size_t alias = 0;
        for (size_t j = 0; j < count; ++j) {
            const uint8_t tag = tags[j];
            auto& e = values[j];
            if (tag <= mask) e.scalar = tag;
            else if (tag == 8 && mask == 1) {
                e.binary = std::make_shared<Packed>((size_t(n) + 63) / 64);
                transfer(read_bytes, level, e.binary->data(), e.binary->size() * sizeof(uint64_t));
                if (n % 64 && (e.binary->back() >> (n % 64)))
                    throw std::invalid_argument("invalid checkpoint padding");
            } else if (tag == 9 && mask == 7) {
                e.data = std::make_shared<Coeff>(n);
                transfer(read_bytes, level, e.data->data(), n);
                if (std::any_of(e.data->begin(), e.data->end(),
                                [](uint8_t x) { return x > 7; }))
                    throw std::invalid_argument("invalid checkpoint coefficient");
            } else if (tag == 10) {
                const uint32_t ref = aliases[alias++];
                if (ref >= j || values[ref].is_scalar())
                    throw std::invalid_argument("invalid checkpoint reference");
                e = values[ref];
            } else throw std::invalid_argument("invalid checkpoint tag");
        }
        transfer(end_read, level);
        return values;
    }
};
} // namespace wd

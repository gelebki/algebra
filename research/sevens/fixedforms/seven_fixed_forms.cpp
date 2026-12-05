// Build: c++ -O3 -std=c++17 seven_fixed_forms.cpp -o seven_fixed_forms
// Run: ./seven_fixed_forms 32 9 11 13 15 17
// Exhaustive restricted six-term witness search at a small scale divisible by four.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;

Integer tetra(Integer x) { return x * (x - 1) * (x + 1) / 6; }

void check_band(Integer D, Integer C) {
    const Integer h = C * D;
    const Integer low = 3 * C * h * h / 2;
    const Integer high = 3 * C * h * h;
    std::vector<unsigned char> seen(high - low + 1, 0);
    for (Integer v = 0; v <= 4 * C; ++v) {
        const Integer u = D * v / 4;
        for (Integer b = 0; b <= h; ++b) {
            for (Integer d = -h; d <= h; ++d) {
                if (std::abs(u - d) > h - b || std::abs(u + d) > h + b) continue;
                const Integer base = C * (h*h - 1 + 2*(u*u + b*b + d*d)) + v*b*d;
                for (Integer y = 0, s = base; s <= high && y <= h; ++y, s = base + C*y*y) {
                    if (s < low) continue;
                    if ((s-low) % 8191 == 0 && !seen[s-low]) {
                        const Integer left = h-b, right = h+b;
                        const Integer r = tetra(left+u-d) + tetra(left-u+d)
                                        + tetra(h+y) + tetra(h-y)
                                        + tetra(right+u+d) + tetra(right-u-d);
                        if (r != D*s) throw std::logic_error("six-index reconstruction failed");
                    }
                    seen[s-low] = 1;
                }
            }
        }
    }
    const auto first = std::find(seen.begin(), seen.end(), 0);
    std::cout << "D=" << D << " C=" << C << " residuals=" << seen.size()
              << " missed=" << std::count(seen.begin(), seen.end(), 0);
    if (first != seen.end()) std::cout << " first_missing_s=" << low + (first - seen.begin());
    std::cout << '\n';
}

// Direct paired-centre identity. Each of the three offsets is independent.
void check_diagonal_band(Integer D, Integer C) {
    const Integer h = C*D;
    const Integer low = 3*C*h*h/2;
    const Integer high = 3*C*h*h;
    std::vector<unsigned char> seen(high-low+1, 0);
    for (Integer v=0; v<=4*C; ++v) {
        const Integer u=D*v/4;
        for (Integer x=0; x<=h+u; ++x) {
            for (Integer z=0; z<=h-u; ++z) {
                const Integer quad = (4*C+v)*x*x + (4*C-v)*z*z;
                if (quad%4 != 0) continue;
                const Integer base = C*(h*h-1+2*u*u) + quad/4;
                for (Integer y=0, s=base; y<=h && s<=high; ++y, s=base+C*y*y) {
                    if (s < low) continue;
                    if ((s-low)%8191 == 0 && !seen[s-low]) {
                        const Integer r = tetra(h+u+x)+tetra(h+u-x)+tetra(h+y)
                                        + tetra(h-y)+tetra(h-u+z)+tetra(h-u-z);
                        if (r != D*s) throw std::logic_error("direct pair reconstruction failed");
                    }
                    seen[s-low] = 1;
                }
            }
        }
    }
    const auto first=std::find(seen.begin(), seen.end(), 0);
    std::cout << "D=" << D << " C=" << C << " diagonal residuals=" << seen.size()
              << " missed=" << std::count(seen.begin(), seen.end(), 0);
    if (first != seen.end()) std::cout << " first_missing_s=" << low + (first-seen.begin());
    std::cout << '\n';
}

int main(int argc, char **argv) {
    const bool diagonal = argc > 1 && std::string(argv[1]) == "--diagonal";
    const int first = diagonal ? 2 : 1;
    if (argc < first + 2) return 1;
    const Integer D = std::stoll(argv[first]);
    if (D < 4 || D > 512 || D % 4 != 0) return 1;
    for (int i = first+1; i < argc; ++i) {
        const Integer C = std::stoll(argv[i]);
        if (C < 1 || C > 32 || D*C > 2048) return 1;
        if (diagonal) check_diagonal_band(D, C);
        else check_band(D, C);
    }
}

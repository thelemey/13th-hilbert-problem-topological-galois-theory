// Coefficients of Delta^21 * (729 delta)^15 over F_43, note 21.
// The driver verify_threshold.py supplies two weighted homogeneous factors.
// Store the exponent of t = r^2. The exponent of s is determined by weight.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

struct Term { int t, c, d, value; };

int main() {
    constexpr int p = 43, weight = 21*42 + 15*30;
    constexpr int T = weight/2+1, C = weight/6+1, D = weight/7+1;
    auto index = [](int i, int j, int k) { return (k*C+j)*T+i; };
    std::vector<std::int32_t> old(T*C*D), next(T*C*D);
    old[0] = 1;
    int total = 0;
    for (int w : {30,42}) {
        int n;
        if (!(std::cin >> n) || n < 1 || n > 200) return 2;
        std::vector<Term> terms(n);
        for (auto& m : terms) {
            if (!(std::cin >> m.t >> m.c >> m.d >> m.value)) return 3;
            if (m.t < 0 || m.c < 0 || m.d < 0 || m.value < 1 ||
                m.value >= p || 2*m.t + 6*m.c + 7*m.d > w) return 4;
        }
        const int times = (w == 30 ? 15 : 21);
        for (int power = 0; power < times; ++power) {
            // Different (j,k) write disjoint rows. Each entry is <= 200*42^2.
            for (int k = 0; k <= (total+w)/7; ++k)
                for (int j = 0; 6*j+7*k <= total+w; ++j) {
                    const int pos = index(0,j,k);
                    const int len = (total+w-6*j-7*k)/2+1;
                    std::fill_n(next.data()+pos, len, 0);
                    for (auto m : terms) {
                        if (j < m.c || k < m.d) continue;
                        const int rest = total-6*(j-m.c)-7*(k-m.d);
                        if (rest < 0) continue;
                        const int start = index(0,j-m.c,k-m.d);
                        for (int i = 0; i <= rest/2; ++i)
                            next[pos+m.t+i] += m.value*old[start+i];
                    }
                    for (int i = 0; i < len; ++i) next[pos+i] %= p;
                }
            total += w;
            old.swap(next);
        }
    }
    if (total != weight) return 5;
    // Query only the necessary coefficients. Degrees outside the simplex
    // are zero. The driver handles the final multiplication by d^36.
    int i,j,k;
    while (std::cin >> i >> j >> k) {
        if (i<0 || i>=T || j<0 || j>=C || k<0 || k>=D ||
            2*i+6*j+7*k>weight) std::cout << "0\n";
        else std::cout << old[index(i,j,k)] << '\n';
    }
    return 0;
}

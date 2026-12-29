#include <bits/stdc++.h>
using namespace std;

struct Node { int len, link, nxt[12]; };
static vector<Node> tr(2500005);

pair<bool, int> is_rich(const vector<int>& w) {
    int n = (int)w.size();
    if ((int)tr.size() < n + 5) tr.resize(n + 5);
    tr[0].len = -1; tr[0].link = 0; memset(tr[0].nxt, 0, sizeof(tr[0].nxt));
    tr[1].len = 0;  tr[1].link = 0; memset(tr[1].nxt, 0, sizeof(tr[1].nxt));
    int num = 1, last = 1;
    for (int i = 0; i < n; ++i) {
        int c = w[i], cur = last;
        while (true) {
            int l = tr[cur].len;
            if (i - l - 1 >= 0 && w[i - l - 1] == c) break;
            cur = tr[cur].link;
        }
        if (tr[cur].nxt[c] != 0) return {false, i};
        int nn = ++num;
        tr[nn].len = tr[cur].len + 2;
        memset(tr[nn].nxt, 0, sizeof(tr[nn].nxt));
        if (tr[nn].len == 1) tr[nn].link = 1;
        else {
            int tmp = tr[cur].link;
            while (true) {
                int l = tr[tmp].len;
                if (i - l - 1 >= 0 && w[i - l - 1] == c) break;
                tmp = tr[tmp].link;
            }
            tr[nn].link = tr[tmp].nxt[c];
        }
        tr[cur].nxt[c] = nn;
        last = nn;
    }
    return {true, -1};
}

tuple<double, int, int> max_exp(const vector<int>& w, int lim) {
    int n = min((int)w.size(), lim);
    double best = 0;
    int bL = 0, bp = 1;
    for (int p = 1; p <= n / 2; ++p) {
        int run = 0, mr = 0;
        for (int i = p; i < n; ++i) {
            if (w[i] == w[i - p]) {
                if (++run > mr) mr = run;
            } else {
                run = 0;
            }
        }
        if (mr > 0) {
            double e = (double)(mr + p) / p;
            if (e > best) {
                best = e;
                bL = mr + p;
                bp = p;
            }
        }
    }
    return {best, bL, bp};
}

bool is_pal(const vector<int>& v) {
    for (size_t i = 0, j = v.size(); i < j; ++i) {
        if (v[i] != v[--j]) return false;
    }
    return true;
}

vector<vector<int>> pal_prefixes(const vector<int>& w) {
    vector<vector<int>> res;
    for (size_t k = 1; k <= w.size(); ++k) {
        vector<int> p(w.begin(), w.begin() + k);
        if (is_pal(p)) res.push_back(p);
    }
    return res;
}

vector<int> sigma_k_step(const vector<int>& word, int k) {
    vector<int> out;
    out.reserve(word.size() * 2);
    for (int x : word) {
        if (x == 0) {
            out.push_back(0); out.push_back(1); out.push_back(0);
        } else if (1 <= x && x < k) {
            out.push_back(x + 1);
        } else if (x == k) {
            out.push_back(k + 1);
        } else if (x == k + 1) {
            out.push_back(k + 1); out.push_back(k + 2); out.push_back(k + 1);
        } else if (k + 2 <= x && x < 2 * k + 1) {
            out.push_back(x + 1);
        } else {
            out.push_back(0);
        }
    }
    return out;
}

int main() {
    // Build B_r and R_r for r = 2, 3, 4, 5
    // B_2 = 12122121 (over {1, 2})
    vector<int> B = {1, 2, 1, 2, 2, 1, 2, 1};
    for (int r = 2; r <= 5; ++r) {
        if (r >= 3) {
            // A_r = B_{r-1} r B_{r-1}, B_r = A_r r r A_r
            vector<int> A = B;
            A.push_back(r);
            A.insert(A.end(), B.begin(), B.end());
            vector<int> Bn = A;
            Bn.push_back(r);
            Bn.push_back(r);
            Bn.insert(Bn.end(), A.begin(), A.end());
            B.swap(Bn);
        }
        vector<int> R = B;
        R.insert(R.end(), B.begin(), B.end());
        auto [rR, fiR] = is_rich(R);
        assert(rR && fiR == -1);
        auto [eR, LR, pR] = max_exp(R, (int)R.size());
        assert(LR == 2 * pR);
        auto P = pal_prefixes(R);
        assert((int)P.size() == 2 * r);
        printf("r=%d: |B_%d|=%zu, |R_%d|=%zu, rich=%d, np(R_%d)=%zu, ce(R_%d)=%.8f (%d/%d)\n",
               r, r, B.size(), r, R.size(), (int)rR, r, P.size(), r, eR, LR, pR);

        // Odd d = 2*r + 1 tau-twisted word using unified M r n indexing:
        //   M[0..k-1] = P[0..k-1]  (with M[k-1] = Ptop = R 0 R)
        //   M[k]      = Ptop2 = Ptop 00 Ptop
        //   M[n + 1]  = join00(M[n], tau(M[n - k]), M[n])  for ALL n >= k
        int d = 2 * r + 1;
        vector<int> R0R = R;
        R0R.push_back(0);
        R0R.insert(R0R.end(), R.begin(), R.end());
        P.push_back(R0R);
        int k = (int)P.size();
        assert(k == d);

        auto tau = [&](const vector<int>& w) {
            vector<int> res(w.size());
            for (size_t i = 0; i < w.size(); ++i) {
                res[i] = (w[i] == 0 ? 0 : (w[i] <= r ? w[i] + r : w[i] - r));
            }
            return res;
        };
        auto join00 = [](const vector<int>& a, const vector<int>& b, const vector<int>& c) {
            vector<int> res;
            res.reserve(a.size() + b.size() + c.size() + 4);
            res.insert(res.end(), a.begin(), a.end());
            res.push_back(0); res.push_back(0);
            res.insert(res.end(), b.begin(), b.end());
            res.push_back(0); res.push_back(0);
            res.insert(res.end(), c.begin(), c.end());
            return res;
        };

        const vector<int>& Ptop = P[k - 1];
        vector<int> Ptop2 = Ptop;
        Ptop2.push_back(0); Ptop2.push_back(0);
        Ptop2.insert(Ptop2.end(), Ptop.begin(), Ptop.end());
        vector<int> Qtop2 = tau(Ptop2);

        vector<vector<int>> M = P;
        M.push_back(Ptop2); // M[k] = Ptop2

        // First k + 1 uniform steps reach M[2k + 1] (covering Q[0..k-1] and Qtop2 = tau(M[k]))
        for (int s = 0; s < k + 1; ++s) {
            int n = (int)M.size() - 1;
            M.push_back(join00(M[n], tau(M[n - k]), M[n]));
        }
        // Grow extra recursive steps while size < 800,000
        int target_steps = (r <= 4) ? 5 : 2;
        for (int s = 0; s < target_steps && M.back().size() < 800000; ++s) {
            int n = (int)M.size() - 1;
            M.push_back(join00(M[n], tau(M[n - k]), M[n]));
        }

        // Verify exact morphism identity pi_d(sigma_k^t(A)) + [0,0] == [0,0] + M[k + t] + [0,0]
        // for ALL t >= 0 (including t = 0!)
        vector<vector<int>> pi_map(2 * k + 2);
        pi_map[0] = {0, 0}; pi_map[0].insert(pi_map[0].end(), Ptop2.begin(), Ptop2.end());
        pi_map[k + 1] = {0, 0}; pi_map[k + 1].insert(pi_map[k + 1].end(), Qtop2.begin(), Qtop2.end());
        for (int j = 0; j < k; ++j) {
            vector<int> Qj = tau(P[j]);
            pi_map[1 + j] = {0, 0}; pi_map[1 + j].insert(pi_map[1 + j].end(), Qj.begin(), Qj.end());
            pi_map[k + 2 + j] = {0, 0}; pi_map[k + 2 + j].insert(pi_map[k + 2 + j].end(), P[j].begin(), P[j].end());
        }
        int total_t = (int)M.size() - 1 - k;
        vector<int> z = {0};
        for (int t = 0; t <= total_t; ++t) {
            vector<int> img;
            img.reserve(M[k + t].size() + 4);
            for (int sym : z) {
                const auto& blk = pi_map[sym];
                img.insert(img.end(), blk.begin(), blk.end());
            }
            img.push_back(0); img.push_back(0);
            vector<int> expected;
            expected.reserve(M[k + t].size() + 4);
            expected.push_back(0); expected.push_back(0);
            expected.insert(expected.end(), M[k + t].begin(), M[k + t].end());
            expected.push_back(0); expected.push_back(0);
            assert(img == expected);
            if (t < total_t) z = sigma_k_step(z, k);
        }

        // Build F = [0, 0] ++ M.back() ++ [0, 0] (prefix of w_odd r with trailing 00)
        vector<int> F;
        F.reserve(M.back().size() + 4);
        F.push_back(0); F.push_back(0);
        F.insert(F.end(), M.back().begin(), M.back().end());
        F.push_back(0); F.push_back(0);

        // Verify exact i = 1 factor 0 R_r 0 R_r 0 attainment
        size_t m_att = 2 * R.size() + 3;
        size_t t_att = R.size() + 1;
        vector<int> expected_fac;
        expected_fac.reserve(m_att);
        expected_fac.push_back(0);
        expected_fac.insert(expected_fac.end(), R.begin(), R.end());
        expected_fac.push_back(0);
        expected_fac.insert(expected_fac.end(), R.begin(), R.end());
        expected_fac.push_back(0);
        assert(F.size() >= 1 + m_att);
        assert(equal(expected_fac.begin(), expected_fac.end(), F.begin() + 1));
        for (size_t j = 0; j + t_att < m_att; ++j) {
            assert(expected_fac[j] == expected_fac[j + t_att]);
        }

        auto [richF, fiF] = is_rich(F);
        assert(richF && fiF == -1);
        auto [eF, LF, pF] = max_exp(F, min((int)F.size(), 120000));
        assert((size_t)LF * t_att == m_att * (size_t)pF);
        printf("  -> d=%2d (k=%d, t=0..%d exact): RICH=%d (fail=%d, len=%zu) | i=1 factor OK | maxE=%.8f (%d/%d) | theory=%.8f (%zu/%zu)\n",
               d, k, total_t, (int)richF, fiF, F.size(), eF, LF, pF,
               (double)m_att / (double)t_att, m_att, t_att);
        fflush(stdout);
    }
    return 0;
}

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
        while (true) { int l = tr[cur].len; if (i - l - 1 >= 0 && w[i - l - 1] == c) break; cur = tr[cur].link; }
        if (tr[cur].nxt[c] != 0) return {false, i};
        int nn = ++num; tr[nn].len = tr[cur].len + 2; memset(tr[nn].nxt, 0, sizeof(tr[nn].nxt));
        if (tr[nn].len == 1) tr[nn].link = 1;
        else {
            int tmp = tr[cur].link;
            while (true) { int l = tr[tmp].len; if (i - l - 1 >= 0 && w[i - l - 1] == c) break; tmp = tr[tmp].link; }
            tr[nn].link = tr[tmp].nxt[c];
        }
        tr[cur].nxt[c] = nn; last = nn;
    }
    return {true, -1};
}

tuple<double,int,int> max_exp(const vector<int>& w, int lim) {
    int n = min((int)w.size(), lim);
    double best = 0; int bL = 0, bp = 1;
    for (int p = 1; p <= n / 2; ++p) {
        int run = 0, mr = 0;
        for (int i = p; i < n; ++i) {
            if (w[i] == w[i - p]) { if (++run > mr) mr = run; } else run = 0;
        }
        if (mr > 0) { double e = (double)(mr + p) / p; if (e > best) { best = e; bL = mr + p; bp = p; } }
    }
    return {best, bL, bp};
}

bool is_pal(const vector<int>& v) { for (size_t i=0,j=v.size(); i<j; ++i) if (v[i]!=v[--j]) return false; return true; }
vector<vector<int>> pal_prefixes(const vector<int>& w) {
    vector<vector<int>> res;
    for (size_t k = 1; k <= w.size(); ++k) {
        vector<int> p(w.begin(), w.begin() + k);
        if (is_pal(p)) res.push_back(p);
    }
    return res;
}

int main() {
    // Build B_r and R_r for r = 2, 3, 4, 5!
    // B_2 = 12122121 (over {1,2})
    vector<int> B = {1,2,1,2,2,1,2,1};
    for (int r = 2; r <= 5; ++r) {
        if (r >= 3) {
            // A_r = B_{r-1} r B_{r-1}, B_r = A_r r r A_r
            vector<int> A = B; A.push_back(r); A.insert(A.end(), B.begin(), B.end());
            vector<int> Bn = A; Bn.push_back(r); Bn.push_back(r); Bn.insert(Bn.end(), A.begin(), A.end());
            B.swap(Bn);
        }
        vector<int> R = B; R.insert(R.end(), B.begin(), B.end());
        auto [rR, fiR] = is_rich(R);
        auto [eR, LR, pR] = max_exp(R, R.size());
        auto P = pal_prefixes(R);
        printf("r=%d: |B_%d|=%zu, |R_%d|=%zu, rich=%d, np(R_%d)=%zu, ce(R_%d)=%.8f (%d/%d)\n",
               r, r, B.size(), r, R.size(), (int)rR, r, P.size(), r, eR, LR, pR);

        // Now build odd d = 2*r + 1 tau-twisted word!
        int d = 2 * r + 1;
        vector<int> R0R = R; R0R.push_back(0); R0R.insert(R0R.end(), R.begin(), R.end());
        P.push_back(R0R);
        int k = (int)P.size(); // 2*r + 1 = d!
        auto tau = [&](const vector<int>& w) {
            vector<int> res(w.size());
            for (size_t i = 0; i < w.size(); ++i) res[i] = (w[i] == 0 ? 0 : (w[i] <= r ? w[i] + r : w[i] - r));
            return res;
        };
        auto join00 = [](const vector<int>& a, const vector<int>& b, const vector<int>& c) {
            vector<int> res; res.reserve(a.size()+b.size()+c.size()+4);
            res.insert(res.end(), a.begin(), a.end()); res.push_back(0); res.push_back(0);
            res.insert(res.end(), b.begin(), b.end()); res.push_back(0); res.push_back(0);
            res.insert(res.end(), c.begin(), c.end()); return res;
        };
        vector<vector<int>> Q(k);
        for (int i = 0; i < k; ++i) Q[i] = tau(P[i]);
        vector<int> Ptop = P[k-1];
        vector<int> Ptop2 = Ptop; Ptop2.push_back(0); Ptop2.push_back(0); Ptop2.insert(Ptop2.end(), Ptop.begin(), Ptop.end());
        vector<int> Qtop2 = tau(Ptop2);

        vector<vector<int>> W;
        W.push_back(Q[0]); W.push_back(Ptop); W.push_back(join00(Ptop2, Q[0], Ptop2));
        for (int j = 1; j < k; ++j) W.push_back(join00(W.back(), Q[j], W.back()));
        W.push_back(join00(W.back(), Qtop2, W.back()));
        int n = (int)W.size() - 1;
        // Grow 5 full recursive steps past base (or up to 1.5M chars)!
        int target_steps = (r <= 4) ? 5 : 2;
        for (int s = 0; s < target_steps && W.back().size() < 800000; ++s) {
            W.push_back(join00(W.back(), tau(W[n - k]), W.back()));
            n++;
        }
        auto [richW, fiW] = is_rich(W.back());
        auto [eW, LW, pW] = max_exp(W.back(), min((int)W.back().size(), 120000));
        printf("  -> d=%2d (k=%d, lag=%d): RICH=%d (fail=%d, len=%zu) | maxE=%.8f (%d/%d) | theory=%.8f (%zu/%zu)\n",
               d, k, k, (int)richW, fiW, W.back().size(), eW, LW, pW,
               (double)(2*R.size()+3)/(R.size()+1), 2*R.size()+3, R.size()+1);
        fflush(stdout);
    }
    return 0;
}

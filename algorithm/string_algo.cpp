#include <iostream>
#include <string>
#include <string_view>
#include <vector>
#include <set>
#include <map>
#include <queue>
#include <stack>
#include <deque>
#include <algorithm>
#include <utility>
#include <ranges>
#include <concepts>
#include <cmath>
#include <numeric>
#include <functional>
using namespace std;

using ll = long long;
using ld = long double;
using pll = pair<ll, ll>;
using pdd = pair<double, double>;
using vll = vector<ll>;
using qll = deque<ll>;
using sll = stack<ll>;
using vpll = vector<pll>;
using qpll = deque<pll>;
using vvll = vector<vector<ll>>;
using vvpll = vector<vector<pll>>;

#define pb(...) push_back(__VA_ARGS__)
#define pf(...) push_front(__VA_ARGS__)
#define x first
#define y second
#define all(a) (a).begin(), (a).end()
#define sz(x) static_cast<ll>((x).size())
#define endl "\n"
#define EXPAND(x) x
#define OVERLOAD4_(_1, _2, _3, _4, name, ...) name
#define OVERLOAD4(...) EXPAND(OVERLOAD4_(__VA_ARGS__))
#define rep1(n) rep2(_rep, n)
#define rep2(i, n) rep4(i, 0, n, 1)
#define rep3(i, a, b) rep4(i, a, b, 1)
#define rep4(i, a, b, c) for (ll i = (a); i < static_cast<ll>(b); i += (c))
#define rep(...) EXPAND(OVERLOAD4(__VA_ARGS__, rep4, rep3, rep2, rep1)(__VA_ARGS__))
#define rrep2(i, n) rrep4(i, static_cast<ll>(n) - 1, 0, 1)
#define rrep3(i, a, b) rrep4(i, a, b, 1)
#define rrep4(i, a, b, c) for (ll i = (a); i >= static_cast<ll>(b); i -= (c))
#define rrep(...) EXPAND(OVERLOAD4(__VA_ARGS__, rrep4, rrep3, rrep2, rep1)(__VA_ARGS__))

constexpr char NL = '\n';
constexpr ll MOD1e9add7 = 1e9 + 7;
constexpr ll MOD998244353 = 998244353;

void fast_io() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
}

/*
 * 演算法名稱：雙模數滾動雜湊（Double Rolling Hash）
 *
 * 用途：在 O(1) 時間內取得字串任意子字串 s[l..r) 的雙雜湊指紋，支援快速比對
 *   子字串是否相等。
 *
 * 核心原理：將字串視為進位制整數，同時以兩組互質底數 (131, 137) 與質數模數
 *   (10^9+7, 998244353) 計算前綴雜湊與底數冪次表。
 *
 * 各方法操作邏輯：
 *   - RollingHash(s)：預處理前綴雜湊 h1/h2 與冪次表 p1/p2。
 *   - get(l, r)：利用 (h[r] - h[l] * p[r - l] % M + M) % M 計算半開區間 [l,
 *     r) 的雙雜湊值。
 *
 * 邊界條件與注意事項：
 *   - 索引為 0-indexed，區間為半開區間 [l, r)，須保證 0 <= l <= r <=
 *     s.size()；當 l == r 時回傳 {0, 0}。
 *   - 若搭配二分搜即可在 O(log N) 求兩子字串的最長共同前綴（LCP）與字典序比
 *     較。
 *
 * 適用情境：子字串相等判定、迴文判定（正反串建表）、重複子字串計數。
 *
 * 複雜度：建構 O(N) 時間與空間；get(l, r) 為 O(1)。
 *
 * 使用方式：
 *   RollingHash rh(s);
 *   if(rh.get(l1, r1) == rh.get(l2, r2)) { ... }
 */
class RollingHash {
public:
    static constexpr ll BASE1 = 131, BASE2 = 137;
    static constexpr ll M1 = MOD1e9add7, M2 = MOD998244353;
    vll h1, h2, p1, p2;

    RollingHash(const string& s) {
        ll n = sz(s);
        h1.assign(n + 1, 0);
        h2.assign(n + 1, 0);
        p1.assign(n + 1, 1);
        p2.assign(n + 1, 1);
        rep(i, n) {
            h1[i + 1] = (h1[i] * BASE1 + s[i]) % M1;
            h2[i + 1] = (h2[i] * BASE2 + s[i]) % M2;
            p1[i + 1] = p1[i] * BASE1 % M1;
            p2[i + 1] = p2[i] * BASE2 % M2;
        }
    }

    pll get(ll l, ll r) const {
        ll x1 = (h1[r] - h1[l] * p1[r - l] % M1 + M1) % M1;
        ll x2 = (h2[r] - h2[l] * p2[r - l] % M2 + M2) % M2;
        return {x1, x2};
    }
};

/*
 * 演算法名稱：Z 演算法（Z-Algorithm）
 *
 * 用途：計算 z[i]，即 s 與其後綴 s[i..n-1] 的最長共同前綴（LCP）長度。
 *
 * 操作邏輯：維護目前右端點最遠的匹配區間 [l, r]，當 i <= r 時直接取 min(r -
 *   i + 1, z[i - l]) 作為起點，再向右暴力擴展並更新 [l, r]。
 *
 * 邊界條件與注意事項：若 s 為空字串回傳空 vector；否則 z[0] == s.size()。做
 *   字串匹配時可傳入 pat + "#" + text（須保證 '#' 不出現在原字串）。
 *
 * 適用情境：線性字串匹配、求字串最小週期、前後綴匹配長度統計。
 *
 * 複雜度：時間 O(N)，空間 O(N)。
 *
 * 使用方式：
 *   vll z = z_algorithm(s);
 */
vll z_algorithm(const string& s) {
    ll n = sz(s);
    vll z(n, 0);
    if(n == 0) return z;
    z[0] = n;
    ll l = 0, r = 0;
    rep(i, 1, n) {
        if(i <= r) z[i] = min(r - i + 1, z[i - l]);
        while(i + z[i] < n && s[z[i]] == s[i + z[i]]) z[i]++;
        if(i + z[i] - 1 > r) {
            l = i;
            r = i + z[i] - 1;
        }
    }
    return z;
}

/*
 * 演算法名稱：KMP 演算法（Knuth-Morris-Pratt / 前綴函數 Prefix Function）
 *
 * 用途：計算前綴函數 pi[i]（s[0..i] 最長真前綴同時也是真後綴的長度），並於
 *   O(N + M) 內找出所有匹配位置。
 *
 * 各函數操作邏輯：
 *   - kmp_prefix(s)：依序計算 pi[i]，若 s[i] != s[j] 則沿 j = pi[j - 1] 回
 *     退直至匹配或 j == 0。
 *   - kmp_search(text, pat)：先求 pat 的 pi 表，再掃描 text，當 j ==
 *     pat.size() 時記錄起始位置並令 j = pi[j - 1] 繼續找下一處（支援重疊匹
 *     配）。
 *
 * 邊界條件與注意事項：pat 為空字串時 kmp_search 回傳空 vector；結果位置皆為
 *   0-indexed。
 *
 * 適用情境：單模式串全匹配、最小週期判定（n % (n - pi[n-1]) == 0）、DP 自動
 *   機轉移（KMP Automaton）。
 *
 * 複雜度：時間 O(N + M)，空間 O(N + M)。
 *
 * 使用方式：
 *   vll pi = kmp_prefix(pat);
 *   vll pos = kmp_search(text, pat);
 */
vll kmp_prefix(const string& s) {
    ll n = sz(s);
    vll pi(n, 0);
    rep(i, 1, n) {
        ll j = pi[i - 1];
        while(j > 0 && s[i] != s[j]) j = pi[j - 1];
        if(s[i] == s[j]) j++;
        pi[i] = j;
    }
    return pi;
}

vll kmp_search(const string& text, const string& pat) {
    vll res;
    if(pat.empty()) return res;
    vll pi = kmp_prefix(pat);
    ll j = 0;
    rep(i, sz(text)) {
        while(j > 0 && text[i] != pat[j]) j = pi[j - 1];
        if(text[i] == pat[j]) j++;
        if(j == sz(pat)) {
            res.pb(i - sz(pat) + 1);
            j = pi[j - 1];
        }
    }
    return res;
}

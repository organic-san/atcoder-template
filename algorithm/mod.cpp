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
constexpr int INF32 = 2e9;
constexpr ll INF64 = 4e18;
constexpr ll MOD1e9add7 = 1e9 + 7;
constexpr ll MOD998244353 = 998244353;
// base ^ exp % mod
/*
 * 演算法名稱：模數快速冪（Modular Exponentiation / Binary Exponentiation）
 *
 * 用途：計算 (base^exp) % mod，避免直接連乘造成的溢位與超時。原理：將指數
 *   exp 以二進位展開，若當前最低位為 1 則將結果乘上 base，每輪將 base 平方
 *   並將 exp 右移一位。
 *
 * 複雜度：時間 O(log(exp))，空間 O(1)。
 *
 * 使用方式：
 *   ll ans = mod_pow(2, 100, 998244353); // 計算 2^100 mod 998244353
 */
ll mod_pow(ll base, ll exp, ll mod) {
    ll res = 1;
    while (exp > 0) {
        if (exp & 1) res = res * base % mod;
        base = base * base % mod;
        exp >>= 1;
    }
    return res;
}

template <typename T, typename U> requires requires(const U& b) { T{b}; }
bool chmin(T& a, const U& b) { return b < a ? a = b, true : false; }
template <typename T, typename U> requires requires(const U& b) { T{b}; }
bool chmax(T& a, const U& b) { return a < b ? a = b, true : false; }

// return maximum ok val
template <predicate<ll> F> ll binsearch(ll ok, ll ng, F is_ok) {
    while (max(ok, ng) - min(ok, ng) > 1) {
        ll mid = ok + (ng - ok) / 2;
        (is_ok(mid) ? ok : ng) = mid;
    }
    return ok;
}

constexpr ll floor_div(ll a, ll b) { return a / b - (a % b != 0 && (a < 0) != (b < 0)); }
constexpr ll ceil_div(ll a, ll b) { return a / b + (a % b != 0 && (a < 0) == (b < 0)); }
ll isqrt(ll n) {
    ll r = sqrtl(static_cast<ld>(n));
    while (r > 0 && r > n / r) r--;
    while (r + 1 <= n / (r + 1)) r++;
    return r;
}

constexpr ll DX[] = {1, 0, -1, 0, 1, 1, -1, -1};
constexpr ll DY[] = {0, 1, 0, -1, 1, -1, 1, -1};
constexpr bool in_grid(ll i, ll j, ll H, ll W) { return 0 <= i && i < H && 0 <= j && j < W; }
constexpr bool pos_to_ind(ll x, ll y, ll W) { return x * W + y; }

// cross(a, b): |a||b|sin(theta)
constexpr auto cross = [](const pll& a, const pll& b) { return a.first * b.second - a.second * b.first; };

// compare by arg of vector
constexpr auto argcmp = [](const pll& a, const pll& b) {
    auto half = [](const pll& p) { return p.second < 0 || (p.second == 0 && p.first < 0); };
    return half(a) != half(b) ? half(a) < half(b) : cross(a, b) > 0;
};
// compare by arg of vector with respect to point c
constexpr auto argcmp_at = [](const pll& c) {
    return [c](const pll& a, const pll& b) {
        return argcmp(pll{a.first - c.first, a.second - c.second}, pll{b.first - c.first, b.second - c.second});
    };
};
// compare by position (x, y)
constexpr auto poscmp = [](const pll& a, const pll& b) { 
    return a.first != b.first ? a.first < b.first : a.second < b.second;
};

auto reindex = [](vll& list, ll val) { 
    return lower_bound(all(list), val) - list.begin() + 1;
};

template <typename T, typename U> istream& operator>>(istream& is, pair<T, U>& p) { return is >> p.first >> p.second; }
template <typename T> istream& operator>>(istream& is, vector<T>& v) { for (auto& x : v) is >> x; return is; }
template <typename... Ts> void input(Ts&... xs) { (cin >> ... >> xs); }
#define INT(...) int __VA_ARGS__; input(__VA_ARGS__)
#define LL(...)  ll __VA_ARGS__;  input(__VA_ARGS__)
#define STR(...) string __VA_ARGS__; input(__VA_ARGS__)
#define DOUBLE(...) double __VA_ARGS__; input(__VA_ARGS__)
template <typename... Ts> void input_dec(Ts&... xs) { ((cin >> xs, --xs), ...); }
#define LLm1(...) ll __VA_ARGS__; input_dec(__VA_ARGS__)

template <typename T>
concept Container = ranges::range<T> && !convertible_to<T, string_view>;
template <typename T, typename U> ostream& operator<<(ostream& os, const pair<T, U>& p);
template <Container C> ostream& operator<<(ostream& os, const C& c) {
    const char* sep = "";
    os << "[";
    for (const auto& x : c) os << sep << x, sep = ", ";
    return os << "]";
}
template <typename T, typename U> ostream& operator<<(ostream& os, const pair<T, U>& p) {
    return os << "(" << p.first << ", " << p.second << ")";
}
template <typename... Ts> void print(const Ts&... as) { ((cout << as << ' '), ...); cout << NL; }

#ifdef LOCAL
inline void debug_impl(string_view) { cerr << '\n'; }
template <typename T, typename... Ts> void debug_impl(string_view s, const T& x, const Ts&... xs) {
    size_t p = 0;
    for (int d = 0; p < s.size() && (d || s[p] != ','); ++p)
        d += (s[p] == '(' || s[p] == '[' || s[p] == '{') - (s[p] == ')' || s[p] == ']' || s[p] == '}');
    cerr << s.substr(0, p) << " = " << x;
    if (sizeof...(xs)) cerr << ", ", s.remove_prefix(min(s.size(), s.find_first_not_of(' ', p + 1)));
    debug_impl(s, xs...);
}
#define debug(...) debug_impl(#__VA_ARGS__ __VA_OPT__(,) __VA_ARGS__)
#define ok() (cerr << __LINE__ << "=ok\n")
#else
#define debug(...) (void)0
#define ok() (void)0
#endif
void fast_io() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
}






/*
 * 演算法名稱：模數快速冪（Modular Exponentiation / Binary Exponentiation）
 *
 * 用途：計算 (base^exp) mod m。
 *
 * 操作邏輯：先將 base 正規化至 [0, m - 1]，再依 exp 的二進位位元決定是否將
 *   base 乘入 res，每輪將 base 自乘取模並將 exp 右移 1 位。
 *
 * 邊界條件與注意事項：
 *   - 支援 base < 0 或 base >= m；exp >= 0（exp == 0 時回傳 1 % m）；m >= 1
 *     （若 m > 3e9，base * base 可能溢位 64-bit）。
 *
 * 適用情境：大指數取模運算、質數模數下的費馬小定理求逆元。
 *
 * 複雜度：時間 O(log(exp))，空間 O(1)。
 *
 * 使用方式：
 *   ll ans = mod_pow(2, 100, 998244353);
 */
ll mod_pow(ll base, ll exp, ll m) {
    ll res = 1 % m;
    base = (base % m + m) % m;
    while(exp > 0) {
        if(exp & 1) res = res * base % m;
        base = base * base % m;
        exp >>= 1;
    }
    return res;
}

/*
 * 演算法名稱：費馬小定理求模逆元（Modular Inverse via Fermat's Little
 *   Theorem）
 *
 * 用途：計算整數 a 在質數模數 m 下的乘法反元素 a^(-1) (mod m)。
 *
 * 操作邏輯：直接呼叫 mod_pow(a, m - 2, m)。
 *
 * 邊界條件與注意事項：m 必須為質數且 m >= 2，且 a 不能為 m 的倍數（否則回傳
 *   0，無逆元）。若 m 非質數請改用 number_theory.cpp 的 mod_inv_general。
 *
 * 適用情境：質數模數（如 998244353、10^9+7）下的模意義除法。
 *
 * 複雜度：時間 O(log(m))，空間 O(1)。
 *
 * 使用方式：
 *   ll inv = mod_inv(a, 998244353);
 */
ll mod_inv(ll a, ll m) {
    return mod_pow(a, m - 2, m);
}

/*
 * 演算法名稱：預處理階乘與組合計數（Precomputed Combinations: nCr, nPr, nHr
 *   mod m）
 *
 * 用途：預處理 0 ~ n 的階乘與階乘逆元，O(1) 查詢組合數 C(n, r)、排列數 P(n,
 *   r) 與重複組合 H(n, r)。
 *
 * 各方法操作邏輯：
 *   - 建構子 Combination(n, m)：順推建立 fact[0..n]，用 mod_inv 求
 *     inv_fact[n]，再逆推 inv_fact[0..n-1]。
 *   - nCr(n, r)：計算 fact[n] * inv_fact[r] % m * inv_fact[n - r] % m（亦保
 *     留三參數多載）。
 *   - nPr(n, r)：計算 fact[n] * inv_fact[n - r] % m。
 *   - nHr(n, r)：等價於「n 種相異物可重複選 r 個」，即 nCr(n + r - 1, r)。
 *
 * 邊界條件與注意事項：
 *   - m 必須為質數且 m > 建構上限 n（否則 n! 為 m 的倍數，無法求逆元）。
 *   - 當 r < 0 或 r > n 時，nCr / nPr 皆回傳 0；nHr(0, 0) 回傳 1，其餘 n <=
 *     0 或 r < 0 回傳 0。
 *   - 呼叫 nHr(n, r) 時需確保建構上限 >= n + r - 1。
 *
 * 適用情境：n <= 10^6~10^7 且需多次查詢組合計數的題目。
 *
 * 複雜度：建構 O(n + log(m))，單次查詢 O(1)。
 *
 * 使用方式：
 *   Combination comb(200000, 998244353);
 *   ll c = comb.nCr(10, 3);
 *   ll p = comb.nPr(10, 3);
 *   ll h = comb.nHr(10, 3);
 */
struct Combination {
    ll m;
    vll fact, inv_fact;

    Combination(ll n, ll m) : m(m), fact(n + 1), inv_fact(n + 1) {
        fact[0] = 1;
        rep(i, 1, n + 1) fact[i] = fact[i - 1] * i % m;
        inv_fact[n] = mod_inv(fact[n], m);
        rrep(i, n - 1, 0) inv_fact[i] = inv_fact[i + 1] *(i + 1) % m;
    }

    ll nCr(ll n, ll r) const {
        if(r < 0 || r > n) return 0;
        return fact[n] * inv_fact[r] % m * inv_fact[n - r] % m;
    }

    ll nCr(ll n, ll r, ll mod_arg) const {
        if(r < 0 || r > n) return 0;
        return fact[n] * inv_fact[r] % mod_arg * inv_fact[n - r] % mod_arg;
    }

    ll nPr(ll n, ll r) const {
        if(r < 0 || r > n) return 0;
        return fact[n] * inv_fact[n - r] % m;
    }

    ll nHr(ll n, ll r) const {
        if(n == 0 && r == 0) return 1;
        if(n <= 0 || r < 0) return 0;
        return nCr(n + r - 1, r);
    }
};

/*
 * 演算法名稱：大數 N 小數 R 的組合數（nCr for large n, small r mod m）
 *
 * 用途：當 n 很大無法開陣列預處理，但 r 較小時直接計算 C(n, r) mod m。
 *
 * 操作邏輯：先令 r = min(r, n - r)，接著連乘分子 (n - i) % m 與分母 (i + 1)
 *   % m 共 r 項，最後乘上分母模逆元。
 *
 * 邊界條件與注意事項：m 必須為質數且 min(r, n - r) < m；r < 0 或 r > n 時回
 *   傳 0。
 *
 * 適用情境：n <= 10^18 但 r <= 10^6（或 n - r <= 10^6）的單次／少次組合數計
 *   算。
 *
 * 複雜度：時間 O(min(r, n - r) + log(m))，空間 O(1)。
 *
 * 使用方式：
 *   ll ans = nCr_large_n(1000000000, 5, 998244353);
 */
ll nCr_large_n(ll n, ll r, ll m) {
    if(r < 0 || r > n) return 0;
    r = min(r, n - r);
    ll num = 1, den = 1;
    rep(i, r) {
        num = num *((n - i) % m) % m;
        den = den *(i + 1) % m;
    }
    return num * mod_inv(den, m) % m;
}
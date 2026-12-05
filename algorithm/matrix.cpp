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






using Matrix = vvll;

/*
 * 演算法名稱：矩陣乘法（Matrix Multiplication，支援指定模數）
 *
 * 用途：計算兩個矩陣 A (n × m) 與 B (m × p) 的乘積。
 *
 * 操作邏輯：配置 n × p 零矩陣 C，以 i -> k -> j 順序遍歷並在 A[i][k] == 0
 *   時跳過，累加 (C[i][j] + A[i][k] * B[k][j]) % modv；operator* 預設使用
 *   MOD998244353。
 *
 * 邊界條件與注意事項：
 *   - 必須確保 A 的欄數等於 B 的列數，且 A、B 皆非空、元素非負且小於 modv（
 *     避免溢位）。
 *
 * 適用情境：線性轉移矩陣相乘、圖上長度 k 的路徑計數（鄰接矩陣次方）。
 *
 * 複雜度：時間 O(n * m * p)，空間 O(n * p)。
 *
 * 使用方式：
 *   Matrix C = A * B;
 *   Matrix D = mat_mul(A, B, MOD1e9add7);
 */
Matrix mat_mul(const Matrix& A, const Matrix& B, ll modv = MOD998244353) {
    ll n = A.size();
    ll m = B.size();
    ll p = B[0].size();
    Matrix C(n, vll(p));
    rep(i, n) rep(k, m) {
        if(A[i][k] == 0) continue;
        rep(j, p) C[i][j] = (C[i][j] + A[i][k] * B[k][j]) % modv;
    }
    return C;
}

Matrix operator*(const Matrix& A, const Matrix& B) {
    return mat_mul(A, B, MOD998244353);
}

/*
 * 演算法名稱：矩陣乘向量（Matrix-Vector Multiplication）
 *
 * 用途：計算矩陣 A (n × m) 與行向量 v (m × 1) 的乘積。
 *
 * 操作邏輯：依列計算 res[i] = Σ A[i][j] * v[j] % modv；operator* 預設使用
 *   MOD998244353。
 *
 * 邊界條件與注意事項：需確保 A 的欄數等於 v 的長度，且元素非負、小於 modv。
 *
 * 適用情境：矩陣快速冪求得轉移矩陣 M^k 後，乘上初始狀態向量 v 得到第 k 步答
 *   案。
 *
 * 複雜度：時間 O(n * m)，空間 O(n)。
 *
 * 使用方式：
 *   vll res = A * v;
 *   vll res2 = mat_vec_mul(A, v, MOD1e9add7);
 */
vll mat_vec_mul(const Matrix& A, const vll& v, ll modv = MOD998244353) {
    ll n = A.size();
    ll m = v.size();
    vll res(n, 0);
    rep(i, n) rep(j, m) res[i] = (res[i] + A[i][j] * v[j]) % modv;
    return res;
}

vll operator*(const Matrix& A, const vll& v) {
    return mat_vec_mul(A, v, MOD998244353);
}

/*
 * 演算法名稱：矩陣快速冪（Matrix Exponentiation，支援指定模數）
 *
 * 用途：快速計算方陣 A 的 exp 次方 A^exp (mod modv)。
 *
 * 操作邏輯：初始化單位矩陣 res（對角線為 1 % modv），依 exp 二進位位元決定
 *   是否將 base 乘入 res，每輪將 base 自乘平方並把 exp 右移 1 位。
 *
 * 邊界條件與注意事項：A 必須為方陣（n × n），exp >= 0；exp == 0 時回傳單位
 *   矩陣。
 *
 * 適用情境：N <= 10^18 階的線性遞迴（如費氏數列、固定轉移矩陣 DP）加速。
 *
 * 複雜度：時間 O(N^3 log(exp))，空間 O(N^2)。
 *
 * 使用方式：
 *   Matrix res = mod_pow(A, k);
 *   Matrix res2 = mod_pow(A, k, MOD1e9add7);
 */
Matrix mod_pow(const Matrix& A, ll exp, ll modv = MOD998244353) {
    ll n = A.size();
    Matrix res(n, vll(n));
    rep(i, n) res[i][i] = 1 % modv;
    Matrix base = A;
    while(exp > 0) {
        if(exp & 1) res = mat_mul(res, base, modv);
        base = mat_mul(base, base, modv);
        exp >>= 1;
    }
    return res;
}
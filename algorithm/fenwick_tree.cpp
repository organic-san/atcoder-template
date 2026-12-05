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






/*
 * 演算法名稱：樹狀數組 / 二元索引樹（Fenwick Tree / Binary Indexed Tree,
 *   BIT）
 *
 * 用途：支援動態「單點加法修改」、「前綴和／區間和查詢」與「非負陣列前綴和
 *   二分搜」。
 *
 * 核心原理：利用整數二進位最低位元 lowbit(x) = x & (-x) 建立樹狀結構，
 *   list[i] 維護區間 [i - lowbit(i) + 1, i] 的總和。
 *
 * 各方法操作邏輯：
 *   - lowbit(x)：取得 x 二進位最低位的 1 所代表的值。
 *   - add(pos, dlt)：從 pos 開始，不斷令 pos += lowbit(pos) 向上更新所有包
 *     含 pos 的節點。
 *   - query(i)：從 i 開始，不斷令 i -= lowbit(i) 向下累加各段區間和，回傳
 *     [1, i] 總和。
 *   - query(l, r)：回傳 query(r) - query(l - 1)（區間 [l, r] 總和）。
 *   - lower_bound(target)：利用二進位倍增，由高位往低位嘗試累加不超過目標的
 *     區間，找出第一個前綴和 >= target 的位置。
 *
 * 邊界條件與注意事項：
 *   - 索引為 1-indexed（1 ~ size）；add 若傳入 pos <= 0 會直接 return，避免
 *     lowbit(0) == 0 造成無窮迴圈。
 *   - query(l, r) 當 l > r 時回傳 0；若 l <= 0，query(l - 1) 會安全回傳 0。
 *   - lower_bound 要求陣列內所有元素皆 >= 0（前綴和具單調性）；若 target <=
 *     0 回傳 1；若總和 < target 回傳 size + 1。
 *
 * 適用情境：
 *   - 動態單點更新＋區間和查詢、逆序對計數、離散化後動態求第 k 小元素（
 *     Multiset 替代方案）。
 *
 * 複雜度：建構 O(N) 時間與空間；add / query / lower_bound 皆為 O(log N)。
 *
 * 使用方式：
 *   Fenwicktree bit(n);
 *   bit.add(pos, dlt);
 *   ll s = bit.query(l, r);
 *   ll k = bit.lower_bound(val);
 */
class Fenwicktree {
public:
    vll list;
    ll lowbit(ll x) {
        return x &(-x);
    }
    Fenwicktree(ll size): list(size + 1, 0) {}
    void add(ll pos, ll dlt) {
        if(pos <= 0) return;
        for(; pos < sz(list); pos += lowbit(pos)) {
            list[pos] += dlt;
        }
    }
    ll query(ll i) {
        ll sum = 0;
        for(; i > 0; i -= lowbit(i)) {
            sum += list[i];
        }
        return sum;
    }
    ll query(ll l, ll r) {
        return l > r ? 0 : query(r) - query(l - 1);
    }

    ll lower_bound(ll target) {
        if(target <= 0) return 1;
        ll n = sz(list) - 1;
        ll pos = 0, pw = 1;
        while((pw << 1) <= n) pw <<= 1;
        for(; pw > 0; pw >>= 1) {
            if(pos + pw <= n && list[pos + pw] < target) {
                pos += pw;
                target -= list[pos];
            }
        }
        return pos + 1;
    }
};

/*
 * 演算法名稱：雙樹狀數組（Dual Fenwick Tree，支援區間加值＋區間和查詢）
 *
 * 用途：支援動態「區間 [l, r] 同加 val」與「查詢區間 [l, r] 總和」。
 *
 * 核心原理：設差分陣列 D[i] = A[i] - A[i-1]，則前綴和 Σ_{i=1..x} A[i] = (x
 *   + 1) * Σ D[i] - Σ (i * D[i])，以 b1 維護 D[i]，以 b2 維護 i * D[i]。
 *
 * 各方法操作邏輯：
 *   - add(l, r, val)：在 b1 的 l, r+1 處分別加減 val，在 b2 的 l, r+1 處分
 *     別加減 val*l, val*(r+1)。
 *   - prefix_sum(x)：計算 [1, x] 區間和 (x + 1) * b1.query(x) - b2.query(x)
 *     。
 *   - query(l, r)：計算 prefix_sum(r) - prefix_sum(l - 1)。
 *
 * 邊界條件與注意事項：
 *   - 索引為 1-indexed（1 ~ size）；若 l > r，add 不動作、query 回傳 0。
 *   - 須留意 val * x 不超過 64-bit 範圍。
 *
 * 適用情境：
 *   - 只需「區間加法」與「區間總和」時，程式碼比 Lazy Segment Tree 更短、常
 *     數更小。
 *
 * 複雜度：建構 O(N)，單次區間修改／查詢 O(log N)。
 *
 * 使用方式：
 *   RangeFenwick rbit(n);
 *   rbit.add(l, r, val);
 *   ll s = rbit.query(l, r);
 */
class RangeFenwick {
public:
    Fenwicktree b1, b2;
    RangeFenwick(ll size) : b1(size), b2(size) {}

    void add(ll l, ll r, ll val) {
        if(l > r) return;
        b1.add(l, val);
        b1.add(r + 1, -val);
        b2.add(l, val * l);
        b2.add(r + 1, -val *(r + 1));
    }

    ll prefix_sum(ll x) {
        return(x + 1) * b1.query(x) - b2.query(x);
    }

    ll query(ll l, ll r) {
        return l > r ? 0 : prefix_sum(r) - prefix_sum(l - 1);
    }
};
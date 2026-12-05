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
 * 演算法名稱：並查集（Disjoint Set Union, DSU / Union-Find，支援一維與二維
 *   網格）
 *
 * 用途：維護不相交集合的合併、連通性查詢、連通塊大小、連通塊數量與成員列舉
 *   。
 *
 * 核心原理：以 grid[x] < 0 表示 x 為根節點且 -grid[x] 為集合大小；grid[x]
 *   >= 0 表示 x 的父節點，結合「路徑壓縮」與「按大小合併」。
 *
 * 各方法操作邏輯：
 *   - Union_find(N) / Union_find(H, W)：初始化 N（或 H*W）個獨立節點，
 *     num_groups 設為總點數。
 *   - id(x, y)：將二維座標 (x, y) 轉成一維編號 x * W + y。
 *   - findroot(target)：遞迴尋找根節點，並在回溯時把沿途節點直接連到根（路
 *     徑壓縮）。
 *   - combination(a, b)：找兩點根節點，若不同則將較小樹併入較大樹、更新大小
 *     並遞減 num_groups。
 *   - same(a, b)：比較兩點根節點是否相同。
 *   - size(target)：回傳 -grid[findroot(target)]（所屬連通塊大小）。
 *   - groups()：O(1) 回傳目前連通塊總數 num_groups。
 *   - get_groups()：依各節點根節點分組收集並回傳所有非空連通塊成員列表。
 *
 * 邊界條件與注意事項：
 *   - 節點皆為 0-indexed；若 a、b 已在同一連通塊，combination 回傳 false 且
 *     不更動狀態。
 *   - 使用二維建構子時，需自行確保 0 <= x < H 且 0 <= y < W。
 *
 * 適用情境：Kruskal 最小生成樹、圖連通性動態維護、網格合併連通塊大小統計。
 *
 * 複雜度：建構 O(N)；單次 findroot / combination / same / size 均攤 O(α
 *   (N))；groups O(1)；get_groups O(N)。
 *
 * 使用方式：
 *   Union_find dsu(N);
 *   dsu.combination(a, b);
 *   bool ok = dsu.same(a, b);
 *   ll cnt = dsu.groups();
 */
class Union_find {
public:
    ll W;
    ll num_groups;
    vll grid;
    Union_find(ll N): W(N), num_groups(N), grid(N, -1) {}
    Union_find(ll H, ll W): W(W), num_groups(H * W), grid(H * W, -1) {}
    ll id(ll x, ll y) { return x * W + y; }
    ll findroot(this auto&& self, ll target) {
        if(grid[target] < 0) return target;
        else return grid[target] = self(grid[target]);
    };
    bool combination(ll a, ll b) {
        ll aroot = findroot(a);
        ll broot = findroot(b);
        if(aroot == broot) return false;
        if(grid[aroot] > grid[broot]) swap(aroot, broot);
        grid[aroot] += grid[broot];
        grid[broot] = aroot;
        num_groups--;
        return true;
    };
    bool same(ll a, ll b) {
        return findroot(a) == findroot(b);
    }
    ll size(ll target) {
        return -grid[findroot(target)];
    }
    ll groups() const {
        return num_groups;
    }
    vvll get_groups() {
        ll n = sz(grid);
        vll root_buf(n), group_size(n, 0);
        rep(i, n) {
            root_buf[i] = findroot(i);
            group_size[root_buf[i]]++;
        }
        vvll res(n);
        rep(i, n) res[i].reserve(group_size[i]);
        rep(i, n) res[root_buf[i]].pb(i);
        res.erase(remove_if(all(res), [](const vll& v) { return v.empty(); }), res.end());
        return res;
    }
};

/*
 * 演算法名稱：帶權並查集（Weighted Disjoint Set Union / Potential DSU）
 *
 * 用途：維護節點之間的差值（勢能）關係 val[b] - val[a] = w，支援動態加入條
 *   件與矛盾判定。
 *
 * 核心原理：維護 weight[x] = val[x] - val[parent[x]]，路徑壓縮時同步將父節
 *   點權重累加至 weight[x]，使壓縮後 weight[x] 直接表示 val[x] - val[root]
 *   。
 *
 * 各方法操作邏輯：
 *   - find(x)：遞迴找根節點並路徑壓縮，同時累加 weight[x] +=
 *     weight[parent[x]]。
 *   - potential(x)：執行 find(x) 後回傳 weight[x]（即 x 相對於根的勢能）。
 *   - same(a, b)：判斷 a 與 b 是否在同一連通塊。
 *   - diff(a, b)：回傳 potential(b) - potential(a)，即 val[b] - val[a]。
 *   - merge(a, b, w)：加入條件 val[b] - val[a] = w；若兩點已連通則檢查既有
 *     差值是否等於 w，否則合併兩樹並設定新根差值。
 *
 * 邊界條件與注意事項：
 *   - 節點為 0-indexed（0 ~ N-1）。
 *   - 呼叫 diff(a, b) 前必須先確認 same(a, b) 為 true，否則兩點不在同一棵樹
 *     ，差值無意義。
 *   - 若加入的條件與先前條件矛盾，merge 會回傳 false 且不修改集合結構。
 *
 * 適用情境：區間和已知條件推導、相對身高／分數差關係、判定線性差值約束系統
 *   是否矛盾。
 *
 * 複雜度：建構 O(N)，單次 merge / same / diff 均攤 O(α(N))。
 *
 * 使用方式：
 *   WeightedUnionFind wdsu(N);
 *   bool ok = wdsu.merge(a, b, w);
 *   if(wdsu.same(a, b)) ll d = wdsu.diff(a, b);
 */
class WeightedUnionFind {
public:
    vll parent, weight;
    WeightedUnionFind(ll N) : parent(N, -1), weight(N, 0) {}

    ll find(ll x) {
        if(parent[x] < 0) return x;
        ll r = find(parent[x]);
        weight[x] += weight[parent[x]];
        return parent[x] = r;
    }

    ll potential(ll x) {
        find(x);
        return weight[x];
    }

    bool same(ll a, ll b) {
        return find(a) == find(b);
    }

    ll diff(ll a, ll b) {
        return potential(b) - potential(a);
    }

    bool merge(ll a, ll b, ll w) {
        w += potential(a);
        w -= potential(b);
        a = find(a);
        b = find(b);
        if(a == b) return w == 0;
        if(parent[a] > parent[b]) {
            swap(a, b);
            w = -w;
        }
        parent[a] += parent[b];
        parent[b] = a;
        weight[b] = w;
        return true;
    }
};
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
 * 演算法名稱：網格圖演算法集合（Grid BFS / Flood Fill / 二維前綴和）
 *
 * 用途：在 H × W 二維網格上支援 4／8 方向最短路徑、連通塊計數與 O(1) 子矩
 *   形總和查詢。
 *
 * 各方法操作邏輯：
 *   - in_grid(x, y)：判斷座標是否落在 [0, H) × [0, W) 範圍內。
 *   - BFS(starts, target, move_condi, dirs)：將起點距離設為 0 放入佇列，依
 *     DX/DY 枚舉 dirs（4 或 8）個方向，若在網格內、尚未拜訪且
 *     move_condi(cur, nxt) 為 true 則更新距離與 parent。
 *   - count_components(passable, dirs)：遍歷網格，對每個尚未拜訪且滿足
 *     passable(x, y) 的格子做 BFS 擴展，累計連通塊數。
 *   - build_prefix_sum()：依排容原理建立 (H+1) × (W+1) 二維前綴和陣列 pref
 *     。
 *   - rect_sum(x1, y1, x2, y2)：利用 pref 以 O(1) 回傳子矩形 [x1, x2] ×
 *     [y1, y2] 總和。
 *   - get_path(target)：沿 parent 陣列逆推回起點並反轉，還原最短路徑座標序
 *     列。
 *
 * 邊界條件與注意事項：
 *   - 座標為 0-indexed；BFS 若傳入超出網格的起點會自動跳過。
 *   - target 超出網格（如 {-1, -1}）或不可達時，BFS 回傳 -1、get_path 回傳
 *     空 vector。
 *   - 呼叫 rect_sum 前必須先填好 grid 並呼叫 build_prefix_sum()；若 x1 > x2
 *     或 y1 > y2 回傳 0。
 *
 * 適用情境：
 *   - 迷宮最短步數、多源擴散（如火燒／感染模擬）、島嶼數量統計、靜態子矩陣
 *     加總查詢。
 *
 * 複雜度：建構／BFS／count_components／build_prefix_sum 皆為 O(H * W)；
 *   rect_sum 為 O(1)。
 *
 * 使用方式：
 *   Grid g(H, W);
 *   auto cond = [&](pll cur, pll nxt) { return g.grid[nxt.x][nxt.y] != '#'; };
 *   ll d = g.BFS({{sx, sy}}, {tx, ty}, cond, 4);
 *   vpll path = g.get_path({tx, ty});
 *   g.build_prefix_sum();
 *   ll s = g.rect_sum(x1, y1, x2, y2);
 */
class Grid {
public:
    ll H, W;
    vvll grid;
    vvll dist;
    vvpll parent;
    vvll pref;

    Grid(ll H, ll W) : H(H), W(W), grid(H, vll(W)), dist(H, vll(W, -1)), parent(H, vpll(W, {-1, -1})) {}

    bool in_grid(ll x, ll y) const {
        return 0 <= x && x < H && 0 <= y && y < W;
    }

    template <typename Func>
    ll BFS(
        const vpll& starts, 
        pll target = {-1, -1}, 
        Func move_condi = [](pll, pll) { return true; }, 
        ll dirs = 4
    ) {
        for(ll i = 0; i < H; i++) {
            fill(dist[i].begin(), dist[i].end(), -1);
            fill(parent[i].begin(), parent[i].end(), pll{-1, -1});
        }
        qpll q;

        for(auto [x, y] : starts) {
            if(!in_grid(x, y)) continue;
            if(dist[x][y] == -1) {
                dist[x][y] = 0;
                q.pb({x, y});
            }
        }
        while(!q.empty()) {
            auto [cx, cy] = q.front();
            q.pop_front();
            for(ll d = 0; d < dirs; d++) {
                ll nx = cx + DX[d], ny = cy + DY[d];
                if(!in_grid(nx, ny)) continue;
                if(dist[nx][ny] == -1) {
                    if(!move_condi({cx, cy}, {nx, ny})) continue;
                    dist[nx][ny] = dist[cx][cy] + 1;
                    parent[nx][ny] = {cx, cy};
                    q.pb({nx, ny});
                }
            }
        }
        return in_grid(target.x, target.y) ? dist[target.x][target.y] : -1;
    }

    template <typename Func>
    ll count_components(Func passable, ll dirs = 4) {
        vector<vector<bool>> vis(H, vector<bool>(W, false));
        ll cnt = 0;
        qpll q;
        rep(i, H) rep(j, W) {
            if(vis[i][j] || !passable(i, j)) continue;
            cnt++;
            vis[i][j] = true;
            q.pb({i, j});
            while(!q.empty()) {
                auto [cx, cy] = q.front();
                q.pop_front();
                for(ll d = 0; d < dirs; d++) {
                    ll nx = cx + DX[d], ny = cy + DY[d];
                    if(in_grid(nx, ny) && !vis[nx][ny] && passable(nx, ny)) {
                        vis[nx][ny] = true;
                        q.pb({nx, ny});
                    }
                }
            }
        }
        return cnt;
    }

    void build_prefix_sum() {
        pref.assign(H + 1, vll(W + 1, 0));
        rep(i, H) rep(j, W) {
            pref[i + 1][j + 1] = grid[i][j] + pref[i][j + 1] + pref[i + 1][j] - pref[i][j];
        }
    }

    ll rect_sum(ll x1, ll y1, ll x2, ll y2) const {
        if(x1 > x2 || y1 > y2) return 0;
        return pref[x2 + 1][y2 + 1] - pref[x1][y2 + 1] - pref[x2 + 1][y1] + pref[x1][y1];
    }

    vpll get_path(pll target) {
        auto [tx, ty] = target;
        if(!in_grid(tx, ty) || dist[tx][ty] == -1) return {};
        vpll path;
        for(pll cur = target; cur != pll{-1, -1}; cur = parent[cur.x][cur.y]) {
            path.pb(cur);
        }
        reverse(path.begin(), path.end());
        return path;
    }
};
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
 * 演算法名稱：圖論常用演算法集合（BFS / 0-1 BFS / Dijkstra / 拓樸排序 / 二
 *   分圖判定 / 連通塊）
 *
 * 用途：整合無權與帶權圖的單源／多源最短路徑、路徑還原、DAG 拓樸排序、二分
 *   圖判定與連通塊列舉。
 *
 * 各方法操作邏輯：
 *   - add_edge(from, to, twoway)：加入無權邊至 graph（twoway=true 時雙向加
 *     入）。
 *   - add_weighted_edge(from, to, w, twoway)：加入帶權邊至 wgraph（供
 *     zero_one_BFS / dijkstra 使用）。
 *   - BFS(starts, target)：無權圖單源／多源 BFS；以 deque 逐層擴展並更新
 *     dist 與 parent。
 *   - zero_one_BFS(starts, target)：邊權僅為 0 或 1 的最短路；權重 0 放
 *     deque 前端，權重 1 放後端。
 *   - dijkstra(starts, target)：非負權圖最短路；以最小堆（priority_queue）
 *     鬆弛最短距離。
 *   - topo_sort()：計算所有點入度，以 Kahn 演算法將入度為 0 的點依序輸出。
 *   - is_bipartite()：對每個未著色連通塊執行 BFS 黑白交替著色（0/1），若相
 *     鄰同色則非二分圖。
 *   - connected_components()：對每個未拜訪頂點執行 BFS 收集同連通塊節點。
 *   - get_path(target)：沿 parent 陣列從 target 逆推回起點並反轉，還原最近
 *     一次最短路搜尋之路徑。
 *
 * 邊界條件與注意事項：
 *   - 節點皆為 0-indexed（0 ~ N-1）。
 *   - BFS / zero_one_BFS / dijkstra 每次呼叫皆會重置 dist 與 parent；若
 *     target == -1 則回傳 -1（僅計算 dist 陣列），若不可達亦回傳 -1。
 *   - zero_one_BFS 僅適用於邊權為 0 或 1；dijkstra 不可有負權邊。
 *   - topo_sort 若圖中有環，回傳空 vector（即使 N > 0）。
 *   - is_bipartite 與 connected_components 假設 graph 以無向邊（twoway=true
 *     ）建圖。
 *
 * 複雜度：
 *   - 空間：O(V + E)；BFS / zero_one_BFS / topo_sort / is_bipartite /
 *     connected_components：O(V + E)；dijkstra：O((V + E) log V)。
 *
 * 使用方式：
 *   Graph g(N);
 *   g.add_edge(u, v, true);
 *   g.add_weighted_edge(u, v, w, true);
 *   ll d = g.dijkstra({0}, target);
 *   vll path = g.get_path(target);
 */
class Graph {
public:
    ll N;
    vvll graph;
    vvpll wgraph;
    vll dist, parent;

    Graph(ll size) : N(size), graph(size), wgraph(size), dist(size, -1), parent(size, -1) {}

    void add_edge(ll from, ll to, bool twoway = false) {
        graph[from].pb(to);
        if(twoway) graph[to].pb(from);
    }

    void add_weighted_edge(ll from, ll to, ll w, bool twoway = false) {
        wgraph[from].pb({to, w});
        if(twoway) wgraph[to].pb({from, w});
    }

    ll BFS(const vll& starts, ll target = -1) {
        fill(dist.begin(), dist.end(), -1);
        fill(parent.begin(), parent.end(), -1);
        qll q;

        for(ll s : starts) {
            if(dist[s] == -1) {
                dist[s] = 0;
                q.pb(s);
            }
        }
        while(!q.empty()) {
            ll cur = q.front();
            q.pop_front();
            for(ll next : graph[cur]) {
                if(dist[next] == -1) {
                    dist[next] = dist[cur] + 1;
                    parent[next] = cur;
                    q.pb(next);
                }
            }
        }
        return target == -1 ? -1 : dist[target];
    }

    ll zero_one_BFS(const vll& starts, ll target = -1) {
        fill(dist.begin(), dist.end(), INF64);
        fill(parent.begin(), parent.end(), -1);
        qll q;

        for(ll s : starts) {
            dist[s] = 0;
            q.pb(s);
        }
        while(!q.empty()) {
            ll cur = q.front();
            q.pop_front();
            for(auto [next, w] : wgraph[cur]) {
                if(dist[cur] + w < dist[next]) {
                    dist[next] = dist[cur] + w;
                    parent[next] = cur;
                    if(w == 0) q.pf(next);
                    else q.pb(next);
                }
            }
        }
        for(ll& d : dist) if(d == INF64) d = -1;
        return target == -1 ? -1 : dist[target];
    }

    
    ll dijkstra(const vll& starts, ll target = -1) {
        fill(dist.begin(), dist.end(), INF64);
        fill(parent.begin(), parent.end(), -1);
        priority_queue<pll, vpll, greater<pll>> pq;

        for(ll s : starts) {
            dist[s] = 0;
            pq.push({0, s});
        }
        while(!pq.empty()) {
            auto [d, cur] = pq.top();
            pq.pop();
            if(d > dist[cur]) continue;
            for(auto [next, w] : wgraph[cur]) {
                if(dist[cur] + w < dist[next]) {
                    dist[next] = dist[cur] + w;
                    parent[next] = cur;
                    pq.push({dist[next], next});
                }
            }
        }
        for(ll& d : dist) if(d == INF64) d = -1;
        return target == -1 ? -1 : dist[target];
    }

    vll topo_sort() const {
        vll indeg(N, 0);
        rep(u, N) for(ll v : graph[u]) indeg[v]++;
        qll q;
        rep(i, N) if(indeg[i] == 0) q.pb(i);
        vll order;
        order.reserve(N);
        while(!q.empty()) {
            ll cur = q.front();
            q.pop_front();
            order.pb(cur);
            for(ll nxt : graph[cur]) {
                if(--indeg[nxt] == 0) q.pb(nxt);
            }
        }
        if(sz(order) != N) return {};
        return order;
    }

    bool is_bipartite() const {
        vll color(N, -1);
        qll q;
        rep(i, N) {
            if(color[i] != -1) continue;
            color[i] = 0;
            q.pb(i);
            while(!q.empty()) {
                ll cur = q.front();
                q.pop_front();
                for(ll nxt : graph[cur]) {
                    if(color[nxt] == -1) {
                        color[nxt] = color[cur] ^ 1;
                        q.pb(nxt);
                    } else if(color[nxt] == color[cur]) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    vvll connected_components() const {
        vector<bool> vis(N, false);
        vvll comps;
        qll q;
        rep(i, N) {
            if(vis[i]) continue;
            vis[i] = true;
            q.pb(i);
            vll comp;
            while(!q.empty()) {
                ll cur = q.front();
                q.pop_front();
                comp.pb(cur);
                for(ll nxt : graph[cur]) {
                    if(!vis[nxt]) {
                        vis[nxt] = true;
                        q.pb(nxt);
                    }
                }
            }
            comps.pb(move(comp));
        }
        return comps;
    }

    vll get_path(ll target) {
        if(dist[target] == -1) return {};
        vll path;
        for(ll i = target; i != -1; i = parent[i]) path.pb(i);
        reverse(path.begin(), path.end());
        return path;
    }
};


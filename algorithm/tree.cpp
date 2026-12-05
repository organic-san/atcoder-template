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

void fast_io() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
}

/*
 * 演算法名稱：樹論工具集（倍增法 LCA / Euler Tour 子樹區間 / 樹直徑）
 *
 * 用途：處理有根／無根樹的最近公共祖先、兩點距離、k 級祖先查詢、子樹區間判
 *   定與樹直徑計算。
 *
 * 各方法操作邏輯：
 *   - add_edge(u, v)：在無向樹 adj 中加入雙向邊 (u, v)。
 *   - dfs(u, p) / build(root)：以 root 為根執行 DFS，建立進入／離開時間戳
 *     tin/tout（子樹對應半開區間 [tin[u], tout[u])）、子樹大小 sub_size、深
 *     度 depth，以及倍增祖先表 up[k][u]（往上 2^k 步的祖先）。
 *   - is_ancestor(u, v)：利用時間戳區間包含關係 tin[u] <= tin[v] && tout[v]
 *     <= tout[u] 在 O(1) 判斷 u 是否為 v 的祖先。
 *   - kth_ancestor(u, k)：依 k 的二進位位元利用 up 表跳躍，若超出根節點則回
 *     傳 -1。
 *   - lca(u, v)：先將較深點跳至同深度，若相同則回傳；否則由高位往低位同步向
 *     上跳至共同祖先的下一層，回傳 up[0][u]。
 *   - dist(u, v)：回傳 depth[u] + depth[v] - 2 * depth[lca(u, v)]。
 *   - diameter()：兩次 BFS（先從 0 找最遠點 u，再從 u 找最遠點 v），回傳 {
 *     直徑長度, {u, v}}。
 *
 * 邊界條件與注意事項：
 *   - 節點為 0-indexed（0 ~ N-1），須確保輸入圖為連通無環樹（N >= 1）。
 *   - 呼叫 lca / dist / kth_ancestor / is_ancestor 前必須先呼叫 build(root)
 *     ；diameter() 可直接呼叫。
 *   - 若節點數非常大（例如 N >= 2e5），可注意系統遞迴堆疊深度（AtCoder 預設
 *     極大，本機 Windows 測試時可留意）。
 *
 * 適用情境：樹上路徑長度／包含判斷、配合 BIT/SegTree 做子樹加值或子樹查詢、
 *   樹的最長路徑問題。
 *
 * 複雜度：build O(N log N)；diameter O(N)；lca / dist / kth_ancestor O(log
 *   N)；is_ancestor O(1)。
 *
 * 使用方式：
 *   Tree tr(N);
 *   tr.add_edge(u, v);
 *   tr.build(0);
 *   ll p = tr.lca(u, v);
 *   ll d = tr.dist(u, v);
 *   auto [diam, ends] = tr.diameter();
 */
class Tree {
public:
    ll N, LOG;
    vvll adj;
    vll depth, tin, tout, sub_size;
    vvll up;
    ll timer = 0;

    Tree(ll N) : N(N), adj(N), depth(N, 0), tin(N, 0), tout(N, 0), sub_size(N, 0) {
        LOG = 1;
        while((1LL << LOG) <= max(1LL, N)) LOG++;
        up.assign(LOG, vll(N, -1));
    }

    void add_edge(ll u, ll v) {
        adj[u].pb(v);
        adj[v].pb(u);
    }

    void dfs(ll u, ll p) {
        tin[u] = timer++;
        up[0][u] = p;
        rep(k, 1, LOG) {
            up[k][u] = (up[k - 1][u] == -1) ? -1 : up[k - 1][up[k - 1][u]];
        }
        sub_size[u] = 1;
        for(ll v : adj[u]) {
            if(v == p) continue;
            depth[v] = depth[u] + 1;
            dfs(v, u);
            sub_size[u] += sub_size[v];
        }
        tout[u] = timer;
    }

    void build(ll root = 0) {
        timer = 0;
        depth[root] = 0;
        dfs(root, -1);
    }

    bool is_ancestor(ll u, ll v) const {
        return tin[u] <= tin[v] && tout[v] <= tout[u];
    }

    ll kth_ancestor(ll u, ll k) const {
        rep(i, LOG) {
            if(u == -1) break;
            if((k >> i) & 1) u = up[i][u];
        }
        return u;
    }

    ll lca(ll u, ll v) const {
        if(depth[u] < depth[v]) swap(u, v);
        u = kth_ancestor(u, depth[u] - depth[v]);
        if(u == v) return u;
        rrep(k, LOG - 1, 0) {
            if(up[k][u] != up[k][v]) {
                u = up[k][u];
                v = up[k][v];
            }
        }
        return up[0][u];
    }

    ll dist(ll u, ll v) const {
        return depth[u] + depth[v] - 2 * depth[lca(u, v)];
    }

    pair<ll, pll> diameter() const {
        auto bfs_farthest = [&](ll start) -> pll {
            vll d(N, -1);
            qll q;
            d[start] = 0;
            q.pb(start);
            ll far = start;
            while(!q.empty()) {
                ll cur = q.front();
                q.pop_front();
                if(d[cur] > d[far]) far = cur;
                for(ll nxt : adj[cur]) {
                    if(d[nxt] == -1) {
                        d[nxt] = d[cur] + 1;
                        q.pb(nxt);
                    }
                }
            }
            return {far, d[far]};
        };
        auto [u, _] = bfs_farthest(0);
        auto [v, d] = bfs_farthest(u);
        return {d, {u, v}};
    }
};

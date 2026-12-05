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

template <typename T, typename U> requires requires(const U& b) { T{b}; }
bool chmin(T& a, const U& b) { return b < a ? a = b, true : false; }
template <typename T, typename U> requires requires(const U& b) { T{b}; }
bool chmax(T& a, const U& b) { return a < b ? a = b, true : false; }

void fast_io() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
}

/*
 * 演算法名稱：線段樹（Segment Tree，迭代式底層實作）
 *
 * 用途：支援動態「單點覆寫修改（set）」與「任意區間 [l, r) 具結合律運算查詢
 *   （如 min / max / sum / GCD）」。
 *
 * 核心原理：將長度補齊至 2 的冪次 size，以一維陣列 tree[1 .. 2*size-1] 儲存
 *   完全二元樹，葉節點置於 [size, 2*size-1]，內部節點滿足 tree[i] =
 *   op(tree[2*i], tree[2*i+1])。
 *
 * 各方法操作邏輯：
 *   - SegTree(n) / SegTree(v)：以單位元 e() 或初始陣列 v 建構，自底向上合併
 *     計算所有父節點。
 *   - set(p, val)：將葉節點 tree[p + size] 設為 val，並沿 p >>= 1 一路向上
 *     重算父節點。
 *   - get(p)：直接回傳 tree[size + p]。
 *   - query(l, r)：將左閉右開區間 [l, r) 移至葉層，若 l 為右子節點則納入
 *     sml 並 l++，若 r 為右子節點則先 --r 納入 smr，最後合併 op(sml, smr)。
 *   - all_prod()：回傳根節點 tree[1]（整個陣列的聚合結果）。
 *
 * 邊界條件與注意事項：
 *   - 索引為 0-indexed，查詢區間為半開區間 [l, r)；當 l >= r 時 query 回傳
 *     單位元 e()。
 *   - op 必須滿足結合律，且對任意 x 滿足 op(x, e()) == op(e(), x) == x（不
 *     需交換律，因此適用於矩陣乘法或區間狀態合併）。
 *
 * 適用情境：單點更新＋區間極值／GCD／乘積／矩陣合併查詢（BIT 無法處理的非可
 *   逆運算）。
 *
 * 複雜度：建構 O(N)；set / query O(log N)；get / all_prod O(1)；空間 O(N)。
 *
 * 使用方式：
 *   auto op = [](ll a, ll b) { return min(a, b); };
 *   auto e = []() { return INF64; };
 *   SegTree<ll, op, e> seg(v);
 *   seg.set(pos, val);
 *   ll ans = seg.query(l, r);
 */
template <class S, auto op, auto e>
class SegTree {
public:
    ll n, size;
    vector<S> tree;

    SegTree(ll n) : SegTree(vector<S>(n, e())) {}
    SegTree(const vector<S>& v) : n(sz(v)) {
        size = 1;
        while(size < n) size <<= 1;
        tree.assign(2 * size, e());
        rep(i, n) tree[size + i] = v[i];
        rrep(i, size - 1, 1) tree[i] = op(tree[2 * i], tree[2 * i + 1]);
    }

    void set(ll p, S val) {
        p += size;
        tree[p] = val;
        for(p >>= 1; p >= 1; p >>= 1) {
            tree[p] = op(tree[2 * p], tree[2 * p + 1]);
        }
    }

    S get(ll p) const {
        return tree[size + p];
    }

    S query(ll l, ll r) const {
        S sml = e(), smr = e();
        l += size;
        r += size;
        while(l < r) {
            if(l & 1) sml = op(sml, tree[l++]);
            if(r & 1) smr = op(tree[--r], smr);
            l >>= 1;
            r >>= 1;
        }
        return op(sml, smr);
    }

    S all_prod() const {
        return tree[1];
    }
};

/*
 * 演算法名稱：懶標記線段樹（Lazy Segment Tree）
 *
 * 用途：支援動態「區間修改 apply(l, r, f)」、「單點修改／讀取（set / get）
 *   」與「區間查詢 query(l, r)」。
 *
 * 核心原理：每個內部節點額外維護懶標記 lazy[k]，代表「尚未下推給左右子樹的
 *   累積修改」；存取任何不完整覆蓋的子樹前先呼叫 push() 下推標記，修改完再
 *   呼叫 update() 向上更新。
 *
 * 各方法操作邏輯：
 *   - update(k)：令 tree[k] = op(tree[2*k], tree[2*k+1])。
 *   - all_apply(k, f)：將標記 f 立即套用到節點值 tree[k] = mapping(f,
 *     tree[k])，若非葉節點則疊加 lazy[k] = composition(f, lazy[k])。
 *   - push(k)：將 lazy[k] 下推給左右子節點並重設 lazy[k] = id()。
 *   - set(p, val) / get(p)：先由上往下 push 路徑上的所有標記，再讀寫葉節點
 *     （set 最後由下往上 update）。
 *   - query(l, r)：將 [l, r) 邊界路徑上的標記由上往下 push，再以迭代方式合
 *     併區間結果。
 *   - apply(l, r, f)：先下推邊界標記，對完全覆蓋的節點呼叫 all_apply，最後
 *     由下往上 update 邊界節點。
 *
 * 邊界條件與注意事項：
 *   - 索引為 0-indexed，半開區間 [l, r)；若 l == r，query 回傳 e()、apply
 *     直接 return。
 *   - composition(f, g) 定義為「先套用 g 再套用 f」，須滿足 mapping(f,
 *     mapping(g, x)) == mapping(composition(f, g), x)。
 *   - 若做「區間加值＋區間總和」，S 需同時記錄 {sum, len}，讓 mapping 能以
 *     len * f 更新 sum。
 *
 * 適用情境：區間加值／區間賦值／區間仿射變換 (ax + b) 搭配區間極值或總和查
 *   詢。
 *
 * 複雜度：建構 O(N)；set / get / query / apply 皆為 O(log N)；空間 O(N)。
 *
 * 使用方式：
 *   using S = ll; using F = ll;
 *   auto op = [](S a, S b) { return min(a, b); };
 *   auto e = []() { return INF64; };
 *   auto mapping = [](F f, S x) { return x + f; };
 *   auto composition = [](F f, F g) { return f + g; };
 *   auto id = []() { return 0LL; };
 *   LazySegTree<S, op, e, F, mapping, composition, id> seg(v);
 *   seg.apply(l, r, val);
 *   ll ans = seg.query(l, r);
 */
template <class S, auto op, auto e, class F, auto mapping, auto composition, auto id>
class LazySegTree {
public:
    ll n, size, log_n;
    vector<S> tree;
    vector<F> lazy;

    LazySegTree(ll n) : LazySegTree(vector<S>(n, e())) {}
    LazySegTree(const vector<S>& v) : n(sz(v)) {
        size = 1;
        log_n = 0;
        while(size < n) {
            size <<= 1;
            log_n++;
        }
        tree.assign(2 * size, e());
        lazy.assign(size, id());
        rep(i, n) tree[size + i] = v[i];
        rrep(i, size - 1, 1) update(i);
    }

    void update(ll k) {
        tree[k] = op(tree[2 * k], tree[2 * k + 1]);
    }

    void all_apply(ll k, F f) {
        tree[k] = mapping(f, tree[k]);
        if(k < size) lazy[k] = composition(f, lazy[k]);
    }

    void push(ll k) {
        all_apply(2 * k, lazy[k]);
        all_apply(2 * k + 1, lazy[k]);
        lazy[k] = id();
    }

    void set(ll p, S val) {
        p += size;
        rrep(i, log_n, 1) push(p >> i);
        tree[p] = val;
        rep(i, 1, log_n + 1) update(p >> i);
    }

    S get(ll p) {
        p += size;
        rrep(i, log_n, 1) push(p >> i);
        return tree[p];
    }

    S query(ll l, ll r) {
        if(l == r) return e();
        l += size;
        r += size;
        rrep(i, log_n, 1) {
            if(((l >> i) << i) != l) push(l >> i);
            if(((r >> i) << i) != r) push((r - 1) >> i);
        }
        S sml = e(), smr = e();
        while(l < r) {
            if(l & 1) sml = op(sml, tree[l++]);
            if(r & 1) smr = op(tree[--r], smr);
            l >>= 1;
            r >>= 1;
        }
        return op(sml, smr);
    }

    void apply(ll l, ll r, F f) {
        if(l == r) return;
        l += size;
        r += size;
        rrep(i, log_n, 1) {
            if(((l >> i) << i) != l) push(l >> i);
            if(((r >> i) << i) != r) push((r - 1) >> i);
        }
        {
            ll l2 = l, r2 = r;
            while(l2 < r2) {
                if(l2 & 1) all_apply(l2++, f);
                if(r2 & 1) all_apply(--r2, f);
                l2 >>= 1;
                r2 >>= 1;
            }
        }
        rep(i, 1, log_n + 1) {
            if(((l >> i) << i) != l) update(l >> i);
            if(((r >> i) << i) != r) update((r - 1) >> i);
        }
    }
};

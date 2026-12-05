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

void fast_io() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
}

/*
 * 演算法名稱：線性篩與最小質因數分解（Euler Sieve & Smallest Prime Factor,
 *   SPF）
 *
 * 用途：預處理 1 ~ N 的質數表 primes 與每個數的最小質因數 spf，支援 O(1) 質
 *   數判定、O(log x) 質因數分解與列舉所有正因數。
 *
 * 核心原理：線性篩依序枚舉 i 與已知質數 p，當 p > spf[i] 或 i * p > N 時中
 *   止，保證每個合數只被其最小質因數篩掉一次。
 *
 * 各方法操作邏輯：
 *   - Sieve(N)：建立 spf[0..N] 與質數列表 primes。
 *   - is_prime(x)：檢查 2 <= x <= N 且 spf[x] == x。
 *   - factorize(x)：不斷取 p = spf[x] 並將 x 除盡 p，回傳 {質因數, 次方} 列
 *     表（由小到大）。
 *   - divisors(x)：依質因數分解結果逐層乘上 p^0, p^1, ..., p^cnt 展開所有正
 *     因數並排序。
 *
 * 邊界條件與注意事項：
 *   - x 必須滿足 1 <= x <= N（x == 1 時 factorize 回傳空 vector、divisors
 *     回傳 {1}）；is_prime 若 x < 2 或 x > N 會越界（請先確認 x <= N）。
 *   - 建構空間為 O(N)，建議 N <= 10^7。
 *
 * 適用情境：多筆查詢質因數分解、約數枚舉、質數計數。
 *
 * 複雜度：建構 O(N)；is_prime O(1)；factorize O(log x)；divisors O(d(x) log
 *   d(x))（d(x) 為因數個數）。
 *
 * 使用方式：
 *   Sieve sv(1000000);
 *   bool p = sv.is_prime(17);
 *   auto pf = sv.factorize(360);
 *   auto divs = sv.divisors(360);
 */
class Sieve {
public:
    ll N;
    vll spf, primes;

    Sieve(ll N) : N(N), spf(N + 1, 0) {
        rep(i, 2, N + 1) {
            if(spf[i] == 0) {
                spf[i] = i;
                primes.pb(i);
            }
            for(ll p : primes) {
                if(p > spf[i] || i * p > N) break;
                spf[i * p] = p;
            }
        }
    }

    bool is_prime(ll x) const {
        return x >= 2 && x <= N && spf[x] == x;
    }

    vpll factorize(ll x) const {
        vpll res;
        while(x > 1) {
            ll p = spf[x], cnt = 0;
            while(x % p == 0) {
                x /= p;
                cnt++;
            }
            res.pb({p, cnt});
        }
        return res;
    }

    vll divisors(ll x) const {
        vll res = {1};
        for(auto [p, cnt] : factorize(x)) {
            ll cur_sz = sz(res);
            ll mul = 1;
            rep(c, cnt) {
                mul *= p;
                rep(i, cur_sz) res.pb(res[i] * mul);
            }
        }
        sort(all(res));
        return res;
    }
};

/*
 * 演算法名稱：確定性 Miller-Rabin 質數判定（Deterministic Miller-Rabin
 *   Primality Test）
 *
 * 用途：對 64 位元整數（最大至 2^63 - 1）進行高速且 100% 準確的質數判定。
 *
 * 操作邏輯：先用小質數試除，再將 n - 1 拆為 d * 2^s，對 7 個固定底數 {2,
 *   325, 9375, 28178, 450775, 9780504, 1795265022} 搭配 unsigned long long
 *   二進位倍增模乘（龜速乘）執行二次探測；若任一底數無法通過測試則為合數，
 *   全過則必為質數。
 *
 * 邊界條件與注意事項：n < 2 回傳 false；完全使用標準 64-bit 整數運算（不依
 *   賴 __int128），於任何 C++20/23 編譯器與 IDE 皆可正常編譯。
 *
 * 適用情境：n > 10^7（無法開 Sieve）甚至高達 10^18 的質數判定。
 *
 * 複雜度：時間 O(k log^3 n)（k = 7，實務上極快），空間 O(1)。
 *
 * 使用方式：
 *   bool ok = is_prime_ll(1000000000000000003LL);
 */
bool is_prime_ll(ll n) {
    if(n < 2) return false;
    for(ll p : {2LL, 3LL, 5LL, 7LL, 11LL, 13LL, 17LL, 19LL, 23LL, 29LL, 31LL, 37LL}) {
        if(n == p) return true;
        if(n % p == 0) return false;
    }
    using ull = unsigned long long;
    auto mod_mul = [](ull a, ull b, ull m) -> ull {
        ull res = 0;
        a %= m;
        while(b > 0) {
            if(b & 1) {
                res += a;
                if(res >= m) res -= m;
            }
            a <<= 1;
            if(a >= m) a -= m;
            b >>= 1;
        }
        return res;
    };
    auto mod_pow64 = [&](ull base, ull exp, ull m) -> ull {
        ull res = 1;
        base %= m;
        while(exp > 0) {
            if(exp & 1) res = mod_mul(res, base, m);
            base = mod_mul(base, base, m);
            exp >>= 1;
        }
        return res;
    };
    ull un = static_cast<ull>(n);
    ull d = un - 1;
    ll s = 0;
    while((d & 1) == 0) {
        d >>= 1;
        s++;
    }
    for(ull a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if(a % un == 0) continue;
        ull x = mod_pow64(a, d, un);
        if(x == 1 || x == un - 1) continue;
        bool composite = true;
        rep(r, 1, s) {
            x = mod_mul(x, x, un);
            if(x == un - 1) {
                composite = false;
                break;
            }
        }
        if(composite) return false;
    }
    return true;
}

/*
 * 演算法名稱：擴展歐幾里得演算法與一般模逆元（Extended Euclidean Algorithm
 *   & General Modular Inverse）
 *
 * 用途：求解貝祖等式 a*x + b*y = gcd(a, b) 的整數解 (x, y)，並在「模數 m 不
 *   一定為質數」時求 a^(-1) mod m。
 *
 * 操作邏輯：
 *   - extgcd(a, b, x, y)：遞迴至 b == 0 時回傳 a 並設 x = 1, y = 0；回溯時
 *     更新 x = y1, y = x1 - (a / b) * y1。
 *   - mod_inv_general(a, m)：呼叫 extgcd(a, m, x, y)，若 gcd(a, m) == 1（或
 *     -1）則將 x 正規化至 [0, m - 1] 回傳。
 *
 * 邊界條件與注意事項：
 *   - 當 gcd(a, m) != 1 時不存在模逆元，mod_inv_general 回傳 -1；m 須 >= 1
 *     （m == 1 時正規化結果為 0）。
 *
 * 適用情境：一次同餘方程式求解、中國剩餘定理（CRT）、非質數模數下的除法。
 *
 * 複雜度：時間 O(log(min(a, b)))，空間 O(log(min(a, b)))。
 *
 * 使用方式：
 *   ll x, y;
 *   ll g = extgcd(a, b, x, y);
 *   ll inv = mod_inv_general(a, m);
 */
ll extgcd(ll a, ll b, ll& x, ll& y) {
    if(b == 0) {
        x = 1;
        y = 0;
        return a;
    }
    ll x1, y1;
    ll g = extgcd(b, a % b, x1, y1);
    x = y1;
    y = x1 - (a / b) * y1;
    return g;
}

ll mod_inv_general(ll a, ll m) {
    ll x, y;
    ll g = extgcd(a, m, x, y);
    if(g != 1 && g != -1) return -1;
    return (x % m + m) % m;
}

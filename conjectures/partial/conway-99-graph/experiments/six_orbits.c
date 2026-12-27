#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 14
#define MAXV 4

static int typ[N];
static int csize[5] = {2, 2, 2, 2, 6};
static int Bv[5] = {1, 1, 0, 0, 0};
static int r1v[5] = {1, 0, 2, 0, 1};
static int r2v[5] = {0, 1, 0, 2, 1};
static int R[N][N], asg[N][N];
static int rowsum[N], sumX[N], sumr1[N], cnt[N];
static int ip[N][N];
static int T[N][N], tX[N], t1[N], tS[N];
static long long nodes, sols, node_limit;
static int cells[N * (N + 1) / 2][2], ncells;
static int first_col[5], lim_row[5];
static int use_lex, diag_mode;

static void setv(int p, int k, int v) {
  R[p][k] = v;
  asg[p][k] = 1;
  rowsum[p] += v;
  cnt[p]++;
  if (typ[k] <= 1) sumX[p] += v;
  sumr1[p] += r1v[typ[k]] * v;
  ip[p][p] += v * v;
  for (int q = 0; q < N; q++)
    if (q != p && asg[q][k]) {
      ip[p][q] += v * R[q][k];
      ip[q][p] = ip[p][q];
    }
}

static void unsetv(int p, int k) {
  int v = R[p][k];
  for (int q = 0; q < N; q++)
    if (q != p && asg[q][k]) {
      ip[p][q] -= v * R[q][k];
      ip[q][p] = ip[p][q];
    }
  ip[p][p] -= v * v;
  sumr1[p] -= r1v[typ[k]] * v;
  if (typ[k] <= 1) sumX[p] -= v;
  cnt[p]--;
  rowsum[p] -= v;
  asg[p][k] = 0;
  R[p][k] = 0;
}

static int check(int p) {
  int rem = N - cnt[p];
  int need = tS[p] - rowsum[p];
  if (need < 0 || need > MAXV * rem) return 0;
  int needX = tX[p] - sumX[p], need1 = t1[p] - sumr1[p];
  if (needX < 0 || need1 < 0) return 0;
  int needn = T[p][p] - (asg[p][p] ? R[p][p] : 0) - ip[p][p];
  if (needn < 0) return 0;
  if (rem == 0) {
    if (need || needX || need1 || needn) return 0;
  } else {
    int q = need / rem, r = need % rem;
    if (needn < r * (q + 1) * (q + 1) + (rem - r) * q * q) return 0;
    int remX = 0, cap1 = 0;
    for (int k = 0; k < N; k++)
      if (!asg[p][k]) {
        if (typ[k] <= 1) remX++;
        cap1 += r1v[typ[k]];
      }
    if (needX > MAXV * remX || need1 > MAXV * cap1 || needX > need || need1 > 2 * need) return 0;
  }
  for (int q = 0; q < N; q++)
    if (q != p) {
      if (ip[p][q] > T[p][q] - (asg[p][q] ? R[p][q] : 0)) return 0;
      if (cnt[q] == N) {
        if (rem == 0) {
          if (ip[p][q] + R[p][q] != T[p][q]) return 0;
        } else {
          int mx = 0;
          for (int k = 0; k < N; k++)
            if (!asg[p][k] && R[q][k] > mx) mx = R[q][k];
          if (T[p][q] - (asg[p][q] ? R[p][q] : MAXV) - ip[p][q] > need * mx) return 0;
        }
      }
    }
  return 1;
}

static void dfs(int i) {
  if (nodes >= node_limit) return;
  nodes++;
  if (i == ncells) {
    sols++;
    if (sols <= 2) {
      printf("solution %lld\n", sols);
      for (int a = 0; a < N; a++) {
        for (int c = 0; c < N; c++) printf("%d ", R[a][c]);
        printf("\n");
      }
    }
    return;
  }
  int a = cells[i][0], c = cells[i][1];
  int hi = MAXV, step = 1;
  if (a == c) {
    if (diag_mode == 0) {
      if (typ[a] <= 1) hi = 0;
      else { hi = 2; step = 2; }
    } else if (diag_mode == 1) { hi = 2; step = 2; }
  }
  int t = typ[c];
  if (use_lex && a != c && c > first_col[t] && a <= lim_row[t]) {
    int tie = 1;
    for (int k = 0; k < a; k++)
      if (R[k][c] != R[k][c - 1]) { tie = 0; break; }
    if (tie && R[a][c - 1] < hi) hi = R[a][c - 1];
  }
  for (int v = 0; v <= hi; v += step) {
    setv(a, c, v);
    if (c != a) setv(c, a, v);
    if (check(a) && (c == a || check(c))) dfs(i + 1);
    if (c != a) unsetv(c, a);
    unsetv(a, c);
  }
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: six_orbits LEX DIAG ORDER LIMIT [SEED]\n");
    return 2;
  }
  use_lex = atoi(argv[1]);
  diag_mode = atoi(argv[2]);
  const char *ord = argv[3];
  node_limit = atoll(argv[4]);
  int pos = 0;
  for (int i = 0; i < 5; i++) {
    int t = ord[i] - '0';
    first_col[t] = pos;
    lim_row[t] = pos - 1;
    for (int j = 0; j < csize[t]; j++) typ[pos++] = t;
  }
  for (int a = 0; a < N; a++) {
    tS[a] = 12;
    tX[a] = 4 - 2 * Bv[typ[a]];
    t1[a] = 12 - 2 * r1v[typ[a]];
    for (int b = 0; b < N; b++)
      T[a][b] = 12 + (a == b ? 12 : 0) - 3 * Bv[typ[a]] * Bv[typ[b]] - r1v[typ[a]] * r1v[typ[b]] -
                r2v[typ[a]] * r2v[typ[b]];
  }
  if (argc > 5) {
    srand(atoi(argv[5]));
    static int P[N][N];
    for (int a = 0; a < N; a++)
      for (int b = a; b < N; b++) {
        int r = rand() % 10;
        int v = r < 4 ? 0 : r < 8 ? 1 : r < 9 ? 2 : 3;
        if (a == b) v = (rand() % 2) * 2;
        P[a][b] = P[b][a] = v;
      }
    for (int a = 0; a < N; a++) {
      tS[a] = 0;
      tX[a] = 0;
      t1[a] = 0;
      for (int k = 0; k < N; k++) {
        tS[a] += P[a][k];
        if (typ[k] <= 1) tX[a] += P[a][k];
        t1[a] += r1v[typ[k]] * P[a][k];
      }
      for (int b = 0; b < N; b++) {
        int x = P[a][b];
        for (int k = 0; k < N; k++) x += P[a][k] * P[b][k];
        T[a][b] = x;
      }
    }
  }
  for (int a = 0; a < N; a++)
    for (int c = a; c < N; c++) {
      cells[ncells][0] = a;
      cells[ncells][1] = c;
      ncells++;
    }
  dfs(0);
  printf("lex %d diag %d order %s nodes %lld solutions %lld%s\n", use_lex, diag_mode, ord, nodes, sols,
         nodes >= node_limit ? " (limit reached)" : "");
  return 0;
}

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 16
#define MAXV 4

static int T[N], E;
static int R[N][N];
static int tq[N][N], tS[N], tW[N];
static long long nodes, sols, node_limit;
static int ipneed[N];
static int colS[N], colW[N], colN[N];
static int diagmode, ordermode;
static long long show = 1;

static void dfs_row(int a);

static int lex_active(int a, int c) {
  if (c == 0 || T[c] != T[c - 1]) return 0;
  int first = c;
  while (first > 0 && T[first - 1] == T[c]) first--;
  if (a < first) return 1;
  if (ordermode == 1 && a >= first && c - 1 > a) return 1;
  if (ordermode == 0 && a == first && c - 1 > first) return 1;
  if (ordermode == 3 && a == first && c - 1 > first && T[c] == 1) return 1;
  return 0;
}

static void cell(int a, int c, int sum, int sw, int norm) {
  if (nodes >= node_limit) return;
  nodes++;
  if (c == N) {
    if (sum != tS[a] || sw != tW[a]) return;
    if (norm + R[a][a] != tq[a][a]) return;
    for (int b = 0; b < a; b++)
      if (ipneed[b] != 0) return;
    dfs_row(a + 1);
    return;
  }
  int hi = MAXV;
  if (c > a && lex_active(a, c)) {
    int tie = 1;
    for (int k = 0; k < a; k++)
      if (R[k][c] != R[k][c - 1]) { tie = 0; break; }
    if (tie && R[a][c - 1] < hi) hi = R[a][c - 1];
  }
  int rem = N - 1 - c;
  for (int v = 0; v <= hi; v++) {
    if (diagmode && c == a && v != T[a] && v != T[a] + 2) continue;
    int ns = sum + v, nw = sw + T[c] * v, nn = norm + v * v;
    if (ns > tS[a] || nw > tW[a]) break;
    int diag = c == a ? v : (c > a ? R[a][a] : 0);
    if (nn + diag > tq[a][a]) break;
    int need = tS[a] - ns;
    if (need > MAXV * rem) continue;
    if (rem > 0) {
      int q = need / rem, r = need % rem;
      if (tq[a][a] - diag - nn < r * (q + 1) * (q + 1) + (rem - r) * q * q) continue;
    }
    if (c > a) {
      if (colS[c] + v > tS[c]) break;
      if (colW[c] + T[a] * v > tW[c]) break;
      if (colN[c] + v * v > tq[c][c]) break;
    }
    int ok = 1;
    for (int b = 0; b < a; b++)
      if (ipneed[b] - v * R[b][c] < 0) { ok = 0; break; }
    if (!ok) break;
    int bad = 0;
    for (int b = 0; b < a && !bad; b++) {
      int mx = 0;
      for (int k = c + 1; k < N; k++)
        if (R[b][k] > mx) mx = R[b][k];
      if (ipneed[b] - v * R[b][c] > need * mx) bad = 1;
    }
    if (bad) continue;
    for (int b = 0; b < a; b++) ipneed[b] -= v * R[b][c];
    R[a][c] = v;
    R[c][a] = v;
    cell(a, c + 1, ns, nw, nn);
    for (int b = 0; b < a; b++) ipneed[b] += v * R[b][c];
  }
  R[a][c] = 0;
  R[c][a] = 0;
}

static void dfs_row(int a) {
  if (a == N) {
    sols++;
    if (sols <= show) {
      printf("solution\n");
      for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) printf("%d ", R[i][j]);
        printf("\n");
      }
    }
    return;
  }
  int sum = 0, sw = 0, norm = 0;
  int save[N], sS[N], sW[N], sN[N];
  for (int b = 0; b < N; b++) {
    save[b] = ipneed[b];
    sS[b] = colS[b];
    sW[b] = colW[b];
    sN[b] = colN[b];
  }
  for (int c = 0; c < N; c++) {
    colS[c] = colW[c] = colN[c] = 0;
    for (int k = 0; k < a; k++) {
      int v = R[k][c];
      colS[c] += v;
      colW[c] += T[k] * v;
      colN[c] += v * v;
    }
  }
  for (int b = 0; b < a; b++) ipneed[b] = tq[a][b] - R[a][b];
  int ok = 1;
  for (int k = 0; k < a && ok; k++) {
    int v = R[a][k];
    sum += v;
    sw += T[k] * v;
    norm += v * v;
    for (int b = 0; b < a; b++) {
      ipneed[b] -= v * R[b][k];
      if (ipneed[b] < 0) ok = 0;
    }
  }
  if (ok && sum <= tS[a] && sw <= tW[a] && norm <= tq[a][a]) cell(a, a, sum, sw, norm);
  for (int b = 0; b < N; b++) {
    ipneed[b] = save[b];
    colS[b] = sS[b];
    colW[b] = sW[b];
    colN[b] = sN[b];
  }
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: dihedral_orbits LINE DIAG LIMIT [SHOW] [ORDER]\n");
    return 2;
  }
  E = atoi(argv[1]);
  diagmode = atoi(argv[2]);
  node_limit = atoll(argv[3]);
  if (argc > 4) show = atoll(argv[4]);
  if (argc > 5) ordermode = atoi(argv[5]);
  for (int a = 0; a < N; a++) T[a] = 0;
  if (E == 1) {
    for (int a = 0; a < 6; a++) T[a] = 1;
  } else {
    T[0] = 2;
    for (int a = 1; a < 6; a++) T[a] = 1;
  }
  for (int a = 0; a < N; a++) {
    tS[a] = 14 - T[a];
    tW[a] = 6 - (1 + 2 * E) * T[a];
    for (int b = 0; b < N; b++) tq[a][b] = 12 + (a == b ? 12 : 0) - 2 * T[a] * T[b];
  }
  dfs_row(0);
  printf("line %d diag %d nodes %lld solutions %lld%s\n", E, diagmode, nodes, sols,
         nodes >= node_limit ? " (limit reached)" : "");
  return 0;
}

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict, deque
from collections.abc import Iterable
from copy import deepcopy as copy
from fractions import Fraction
from functools import cache, reduce
from heapq import heappop, heappush
from itertools import (
    combinations,
    combinations_with_replacement,
    permutations,
    product,
    count,
    repeat,
    chain,
    accumulate,
    islice,
    pairwise,
    tee,
    zip_longest,
    groupby,
    compress,
    dropwhile,
    filterfalse,
    takewhile,
    starmap,
)
from sortedcontainers import SortedSet, SortedList, SortedDict
import io
import math
import numpy as np
import random
import re
import string
import sys
import time
import operator

# ===== 設定・制限解除 =====
# https://github.com/hirunogohan08/hirunogohan-templates/blob/main/start.py
# https://docs.google.com/document/d/1hXZidjUHJUFaYYOSN34VY6HnevXTv1rL7eIJ5bRqhjQ/edit?tab=t.ylp570je24ai#heading=h.7lfmyfde7zw1
# https://github.com/hirunogohan08/hirunogohan-templates/blob/main/SCC%EF%BC%88%E5%BC%B7%E9%80%A3%E7%B5%90%E6%88%90%E5%88%86%E5%88%86%E8%A7%A3%EF%BC%89.py
# fmt: off
# --- 実行制限 ---
sys.setrecursionlimit(2 * 10**6)

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

try:
    import pypyjit  # type: ignore
    pypyjit.set_param("max_unroll_recursion=-1")
except ImportError:
    pass

# --- 入出力 ---
input = lambda: sys.stdin.readline().rstrip()
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")

def print(*args, sep=" ", end="\n", file=None, flush=False):
    file = file or sys.stdout
    sep = " " if sep is None else sep
    end = "\n" if end is None else end
    file.write(sep.join(map(str, args)) + end)
    flush and file.flush()
# fmt: on

# ===== 定数・リスト =====
LOW = list(string.ascii_lowercase)
UPP = list(string.ascii_uppercase)
NUM = list(string.digits)
INF = float("inf")
# MOD = 998244353
# MOD = 10**9 + 7
DIR4 = [(0, 1), (0, -1), (1, 0), (-1, 0)]
DIR8 = [(-1, 1), (0, 1), (1, 1), (-1, 0), (1, 0), (-1, -1), (0, -1), (1, -1)]
DIR9 = DIR8 + [(0, 0)]
flag, ans, cnt = False, 0, 0


# ===== Go Writing =====
def SCC(V):
    D[V] = L[V] = next(C)
    S.append(V)
    flag[V] = True

    for i in G[V]:
        if D[i] == -1:
            SCC(i)
            L[V] = min(L[V], L[i])
        elif flag[i]:
            L[V] = min(L[V], D[i])

    if L[V] == D[V]:
        T = []

        while not T or T[-1] != V:
            T.append(S.pop())
            flag[T[-1]] = False
        ans.append(T)


N, M = map(int, input().split())
G = [[] for _ in range(N)]
D, L, flag = [-1] * N, [0] * N, [False] * N
S, C, ans = [], count(), []

for _ in range(M):
    A, B = map(int, input().split())
    G[A].append(B)

for i in range(N):
    if D[i] == -1:
        SCC(i)

print(len(ans))

for i in ans[::-1]:
    print(len(i), *i)

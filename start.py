from bisect import bisect_left, bisect_right
from collections import defaultdict, deque, Counter as _Counter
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
import io
import math
import random
import re
import string
import sys
import time
import operator

# from sortedcontainers import SortedSet, SortedList, SortedDict
# import numpy as np

# ===== 設定・制限解除 =====
# https://github.com/hirunogohan08/hirunogohan-templates/blob/main/start.py
# https://docs.google.com/document/d/1hXZidjUHJUFaYYOSN34VY6HnevXTv1rL7eIJ5bRqhjQ/edit?tab=t.ylp570je24ai#heading=h.7lfmyfde7zw1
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
# sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")

def print(*args, sep=" ", end="\n", file=None, flush=False):
    file = file or sys.stdout
    sep = " " if sep is None else sep
    end = "\n" if end is None else end
    file.write(sep.join(map(str, args)) + end)
    flush and file.flush()

# --- 関数 ---
def Counter(A, reverse=False):
    return sorted(_Counter(A).items(), key=lambda x: x[1], reverse=reverse)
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

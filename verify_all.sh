#!/usr/bin/env bash
# 全量验证所有卷子的 Lean 证明
# 用法：在 /d/mathlib-build/mathlib4 环境下运行（本地 lake 会联网失败）
set -u

MATHLIB=/d/mathlib-build/mathlib4
export PATH="/d/mathlib-build/lean437/bin:$PATH"
PROJECT="C:/Users/minna/WorkBuddy/2026-11-29-22-03-58/gaokao2026"

cd "$MATHLIB" || exit 1

total=0
fail=0
warn=0
for d in FullProofs FullProofsI FullProofsII FullProofsSH FullProofsTJ; do
  dir="$PROJECT/$d"
  [ -d "$dir" ] || continue
  echo "========== $d =========="
  for f in "$dir"/*.lean; do
    [ -f "$f" ] || continue
    total=$((total+1))
    b=$(basename "$f")
    log="/tmp/verify_${d}_${b}.log"
    lake env lean "$f" >"$log" 2>&1
    rc=$?
    e=$(grep -c 'error:' "$log" || true)
    w=$(grep -c 'warning:' "$log" || true)
    if [ "$rc" -ne 0 ] || [ "$e" -ne 0 ]; then
      echo "  FAIL $b (rc=$rc errors=$e)"
      head -12 "$log" | sed 's/^/    /'
      fail=$((fail+1))
    elif [ "$w" -ne 0 ]; then
      echo "  WARN $b (warnings=$w)"
      warn=$((warn+w))
    else
      echo "  OK   $b"
    fi
  done
done

# 全局禁用词扫描
echo "========== 禁用词扫描 =========="
forbidden=$(grep -rEn '\b(sorry|axiom|admit)\b' "$PROJECT"/FullProofs*/*.lean 2>/dev/null | wc -l)
echo "  sorry/axiom/admit 命中行数: $forbidden"

echo "========== 汇总 =========="
echo "  文件数: $total"
echo "  失败:   $fail"
echo "  警告:   $warn"
echo "  禁用词: $forbidden"
[ "$fail" -eq 0 ] && [ "$forbidden" -eq 0 ] && echo "  ✅ 全部通过" || echo "  ❌ 存在问题"

import Mathlib.Tactic

/-
  2026 上海卷 第15题（原卷完整结论，选择题）
  对复数 z,w，若"z−w∈R"或"z−w̄∈R"，则称 z 与 w 伴随。若 z 与 w 伴随，
  则 w−i 与 z+i 伴随的充要条件是：
  A. Rez+Rew=0  B. Rez−Rew=0  C. Imz+Imw=0  D. Imz−Imw=0
  答案 C。
  伴随 ⟺ z.im=w.im 或 z.im=−w.im。在 z~w 前提下，
  (w−i)~(z+i) ⟺ (w.im−z.im=2) 或 (w.im+z.im=0)，
  结合 z~w 得充要条件 w.im+z.im=0，即 Imz+Imw=0。
-/

open Complex

/-- z 与 w 伴随：z−w∈R 或 z−w̄∈R。复数属于 R 当且仅当虚部为 0。 -/
def accompany (z w : ℂ) : Prop := (z - w).im = 0 ∨ (z - star w).im = 0

lemma accompany_iff (z w : ℂ) : accompany z w ↔ z.im = w.im ∨ z.im = -w.im := by
  unfold accompany
  constructor <;> intro h
  · rcases h with h | h
    · left; simp at h; linarith
    · right; simp at h; linarith
  · rcases h with h | h
    · left; simp [h]
    · right; simp [h]

lemma accompany_shift (z w : ℂ) :
    accompany (w - Complex.I) (z + Complex.I) ↔ w.im - z.im = 2 ∨ w.im + z.im = 0 := by
  rw [accompany_iff]
  constructor <;> intro h
  · rcases h with h | h
    · left; simp at h; linarith
    · right; simp at h; linarith
  · rcases h with h | h
    · left; simp; linarith
    · right; simp; linarith

example (z w : ℂ) (hac : accompany z w) :
    accompany (w - Complex.I) (z + Complex.I) ↔ z.im + w.im = 0 := by
  rw [accompany_iff] at hac
  rw [accompany_shift]
  constructor
  · intro h
    rcases h with h | h
    · rcases hac with hac | hac <;> linarith
    · linarith
  · intro h
    right
    linarith

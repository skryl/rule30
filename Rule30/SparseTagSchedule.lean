import Rule30.SparseTagJob
import Rule30.SparseTagView
import Rule30.HiddenTileCurtainPacket

/-!
A linear-space timing budget. The late checkpoints start after
the entire list of comparisons. Every positive source reports
in the early interval by the logarithmic bound on pass count.
-/
namespace Rule30.SparseTag.Shared

open Preview (level cover)

def age (n d : Nat) := 12*Preview.age n d
def span (m : Nat) := 12*Preview.span m

theorem start (n : Nat) : age n 0=0 := by rw [age,Preview.initial,Nat.mul_zero]

theorem step (n d : Nat) : age n (d+1)=age n d+span (cells n d) := by
  rw [age,Preview.step,Nat.mul_add,age,span]

theorem early (n d : Nat) (h : d≤n.log2+3) :
    level (cells n d) ≤ band n := by
  have e := (Preview.spread n d).2
  have l := Preview.low (cells n d).log2
  have r := budget n
  have t := Nat.log2_le_self n
  rcases Preview.gap (cells n d).log2 (256*((n+3)/4-1)) with a|a
  · exact a
  change 256*band n≤_ at a
  omega

theorem short (n d : Nat) (h : level (cells n d)≤band n) :
    age n d≤6144*band n := by
  have e := (Preview.spread n d).1
  have u : (cells n d).log2<256*level (cells n d) := Preview.less _
  unfold age Preview.age
  omega


theorem times (n d : Nat) :
    age n d≤6144*band n ∨ 783360*band n≤age n d := by
  have := early n 0 (Nat.zero_le _)
  rcases Preview.gap (cells n d).log2 (256*((n+3)/4-1)) with a|a
  · exact .inl (short n d a)
  change 256*band n≤level (cells n d) at a
  right;unfold age Preview.age;omega

theorem timely {w : Bits} {d : Nat} (p : prior w d) (a : Reaches (startAt w)) :
    age w.length d≤6144*band w.length :=
  short _ d (early _ _ (Nat.le_of_lt (depthBound p a)))

theorem increasing (n j k : Nat) (h : j<k) : age n j<age n k :=
  Nat.mul_lt_mul_of_pos_left (Preview.increasing n j k h) (by decide)

end Rule30.SparseTag.Shared

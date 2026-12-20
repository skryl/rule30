import Rule30.BlankCodeTwins
import Rule30.Front

/-!
A finite row containing a pair of specified clusters has at
most one finite past at a given age. Use absolute positions for
the equality of seeds, and offsets for the cluster description.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}


namespace PairWord

def tile (w : Nat) (r : Int) := if 0≤r ∧ r<13 then w.testBit r.toNat else false
def pattern (w : Nat) (i : Int) : Row := fun r => tile w r || tile w (r-i)

theorem shape (f : Whole x b c) (v : 13≤i) (e : c=b+i+d)
    (a : Twins x b i d) {w : Nat} (h : word x b 13=w) (r : Int) :
    x (b+r)=pattern w i r := by
  have g := a.gap
  have p := a.copy
  obtain ⟨_,_,_,l,_⟩ := a
  have k := l.hi
  have first (u : Int) (lo : 0≤u) (hi : u<13) : x (b+u)=w.testBit u.toNat := by
    have q := word_bit x b (show u.toNat<13 by omega)
    rw [h,Int.toNat_of_nonneg lo] at q
    exact q.symm
  unfold pattern tile
  by_cases low : r<0
  · rw [f.first.2 _ (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  by_cases left : r<13
  · rw [first r (by omega) left,if_pos (by omega),if_neg (by omega),Bool.or_false]
  by_cases mid : r<i
  · have q := g (r-13).toNat (by omega)
    rw [show b+13+↑(r-13).toNat=b+r by omega] at q
    rw [if_neg (by omega),if_neg (by omega),q]
    rfl
  by_cases right : r<i+13
  · have q := p (r-i).toNat (by omega)
    rw [show b+i+↑(r-i).toNat=b+r by omega,Int.toNat_of_nonneg (by omega)] at q
    rw [q,first (r-i) (by omega) (by omega),if_neg (by omega),if_pos (by omega),Bool.false_or]
  rw [f.ends _ (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem shift (x : Row) (b : Int) (t : Nat) (i : Int) :
    run (fun j => x (b+j)) t i=run x t (b+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,Int.add_assoc,Int.add_sub_assoc]

/-- If a second finite seed produces the same normalized row
after seven ticks, it is the original seed up to translation. -/
theorem recover (f : Whole x b c) (z : Ends y)
    (h : ∀r, run x 7 (b-7+r)=run y 7 (-7+r)) : (fun i => x (b+i))=y := by
  obtain ⟨k,l⟩ := z
  apply Classical.byContradiction
  intro neg
  apply run_ne_of_bounded (r:=max (c-b) k) neg _ 7
  · funext i
    rw [shift]
    have h' := h (i+7)
    rwa [show b-7+(i+7)=b+i by omega,show (-7:Int)+(i+7)=i by omega] at h'
  intro i high
  exact (f.ends (b+i) (by omega)).trans (l _ (by omega)).symm

end PairWord

end Rule30.BlankCode

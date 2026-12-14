import Rule30.QuickLibraryRankStartRun

/-!
A 64-cell entrance followed by the same thirteen-cell comparison at
each later hop. A low carry stops in the first two cells. With a
high carry, reversing only the computed bit forces a stop in the third
cell, regardless of how far the unaltered comparison would have gone.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal

def Probe (y : Row) (v : Int) :=
  (∀ i, max v (-60)<i → i≤4 → y i=plate i) ∧
  (if v≤ -60 then First y 5 v else v≤4 ∧ y v≠plate v)

def reverse (x : Row) (m : Nat) :=
  moving (Seal.edit (moving x (1152*m+759)) 1) 393

variable {x y : Row} {v : Int} {c d : Bool}

theorem probe (h : Rightmost base y v) (bound : v≤4) : Probe y v := by
  have lo (i : Int) (le : i≤4) : base i=plate i :=
    (Courier.patch aligned true true true).low i (by omega)
  refine ⟨fun i a b => (h.2 i (by omega)).symm.trans (lo _ b),?_⟩
  split
  next a => exact detect aligned (by omega) (i:=true) (l:=true) (b:=true) h
  exact ⟨bound,by rw [←lo _ bound]; exact Ne.symm h.1⟩

theorem Ready.blocked (g : Ready x c d) (m : Nat) (a : admissionBit x m=false) :
    Probe (cycle x (m+1)) 3 ∨ Probe (cycle x (m+1)) 2 := by
  rcases g.refuses m a with h|h
  · exact Or.inl (probe h (by decide))
  exact Or.inr (probe h (by decide))

theorem Ready.closed (g : Ready x c d) (diff : c≠d) (m : Nat) :
    Probe (cycle x (m+1)) 3 ∨ Probe (cycle x (m+1)) 2 :=
  g.blocked m (g.silent diff m)

theorem Ready.cut (g : Ready x c d) (m : Nat) (a : admissionBit x m=true) :
    Rightmost base (reverse x m) 1 ∧ Probe (reverse x m) 1 := by
  let z := moving x (1152*m+759)
  have e : Rightmost z (Seal.edit z 1) 1 :=
    ⟨Ne.symm ((Seal.edit_exact z 1 1).mpr rfl),fun _ _ => (if_neg (by omega)).symm⟩
  have f : Rightmost (moving z 393) (reverse x m) 1 :=
    ⟨(e.after 393).1,Seal.above e.2 393⟩
  have u : moving z 393=cycle x (m+1) := by
    unfold z cycle
    rw [←moving_add,show 1152*m+759+393=1152*(m+1) by omega]
  rw [u] at f
  have same := (g.opens m).mp a
  have r : Rightmost base (reverse x m) 1 := by
    constructor
    · rw [←same 1 (by decide)]
      exact f.1
    intro i hi
    exact (same i (by omega)).symm.trans (f.2 i hi)
  exact ⟨r,probe r (by decide)⟩

theorem Ready.lower (g : Ready x c d) (m : Nat) (v : Int) (far : v≤ -60)
    (e : Upper v (cycle x (m+1)) base) : admissionBit x m=true :=
  (g.opens m).mpr (fun _ _ => e _ (by omega))

theorem positive (m : Nat) (h : 0<m) :
    ∃ v≤3, Rightmost base (cycle base m) v ∧ Probe (cycle base m) v := by
  obtain ⟨k,z,t⟩ := factor m h
  have flip := (location (Courier.patch aligned true true true) (4+k)).2.2
  have e : cycle base m=Courier.visit base (4+k) (2*z+1) := by
    rw [cycle,t,Nat.mul_comm 1152]
    have w := level base 4 k (2*z+1)
    unfold Courier.visit at w
    rw [show 1152=periodAt 4 by decide,w]
    rfl
  have g : Rightmost base (cycle base m) (marker base 5 (4+k)) := by
    rw [e]
    exact odd flip _
  have hi : marker base 5 (4+k)≤3 := by
    apply Int.le_of_not_gt
    intro c
    exact g.1 ((original.live m).high _ c).symm
  exact ⟨_,hi,g,probe g (by omega)⟩

theorem first (m : Nat) :
    Probe (cycle base (2*m+1)) 3 ∧ admissionBit base (2*m)=false := by
  have z := (original.live (2*m+1)).input.1
  rw [status,if_neg (by omega),Bool.not_false] at z
  have h : Rightmost base (cycle base (2*m+1)) 3 := by
    refine ⟨?_,fun i hi => ((original.live (2*m+1)).high i hi).symm⟩
    rw [original.input.1,z]; decide
  exact ⟨probe h (by decide),by rw [ticket,decide_eq_false (by omega)]⟩

end Rule30.Quick.Seven.Library.Rank.Start

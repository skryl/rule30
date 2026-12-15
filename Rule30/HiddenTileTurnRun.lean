import Rule30.HiddenTileTurnCheck

/-! A one-bit read at the end of the first nine common pairs
distinguishes the two pulses. No suffix condition is required
once this bit has been exposed. -/
namespace Rule30.HiddenTile.Turn
open Pace
open Ruler (frame)
open Buffer (Signal idlePair)

variable {u : Prefix} {x : Row} {j : Int} {b : Bool} {n t : Nat}

def Present (x : Row) (j : Int) (t : Nat) (u : Prefix) :=
  Strip (frame x t) j u.1 u.2

theorem Present.next (h : Present x j t u) : Present x j (t+1) (grow u) := by
  obtain ⟨k,v⟩ := u
  unfold Present at *
  simp only [grow] at *
  split
  · rename_i f
    rcases h.branch with a | a
    · exact a.next.trim (by omega) rfl
    exact a.next.trim (by omega) f.symm
  exact h.next.trim (by omega) rfl

theorem pathStep (h : Present x j 0 u) (r : Nat) :
    Present x j r (path u r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.next

theorem header (p : Present x j t u) (g : head n u=true) (z : t+n=9) :
    (∀ s, t≤s → s<9 → Strip (frame x s) j 2 (idlePair s)) ∧ frame x 9 j=false := by
  induction n generalizing t u with
  | zero =>
    rw [head,decide_eq_true_eq] at g
    refine ⟨fun _ _ _ => False.elim (by omega),?_⟩
    have q := (show Strip (frame x t) j _ _ from p).trim (m:=1) g.1 g.2 0 (by decide)
    rwa [show t=9 by omega,Int.natCast_zero,Int.add_zero] at q
  | succ n ih =>
    rw [head,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨a,w⟩ := ih p.next g.2 (by omega)
    refine ⟨?_,w⟩
    intro s lo hi
    by_cases h : s=t
    · rw [h]
      rw [show 8-n=t by omega] at g
      exact (show Strip (frame x t) j _ _ from p).trim g.1.1 g.1.2
    exact a _ (by omega) hi

theorem contact (s : Signal x j b) :
    (∀ r, r<9 → Strip (frame x r) j 2 (idlePair r)) ∧ frame x 9 j=b := by
  cases b
  · have q := s.2
    rw [show Buffer.wait false=0 by decide] at q
    obtain ⟨i,l,u⟩ := q
    have p := header (show Present x j 0 (seam.width i,seam.value i) from u)
      (arrive ⟨i,l⟩) rfl
    exact ⟨fun _ => p.1 _ (by omega),p.2⟩
  have q := s.1 9 (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  exact ⟨fun t h => s.1 t (by change t<17;omega),q⟩

theorem transfer (p : Present x j t u) (g : check b n u=true) (z : t+n=69) :
    (∀ s, t≤s → s<69 → Strip (frame x s) j 2 (tone s)) ∧
      (tip b).On (frame x 69) j := by
  induction n generalizing t u with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    refine ⟨fun _ _ _ => False.elim (by omega),leaf b,g.1,?_⟩
    rw [show 69=t by omega]
    exact (show Strip (frame x t) j _ _ from p).trim g.2.1 g.2.2
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨a,w⟩ := ih p.next g.2 (by omega)
    refine ⟨?_,w⟩
    intro s lo hi
    by_cases h : s=t
    · rw [h]
      rw [show 68-n=t by omega] at g
      exact (show Strip (frame x t) j _ _ from p).trim g.1.1 g.1.2
    exact a _ (by omega) hi

theorem signal (s : (tip b).On x j) : Signal x j b := by
  cases b
  · refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),?_⟩
    rw [show Buffer.wait false=0 by decide,Ruler.origin]
    exact s
  have p : (table Piece.middle 51).On x j := s
  exact ⟨fun r h => Rail.regular p (by decide) (by change r<17 at h;omega),
    Rail.history p (t:=17) (by decide)⟩

end Rule30.HiddenTile.Turn

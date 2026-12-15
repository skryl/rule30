import Rule30.HiddenTileIvyDistance

/-! Two ordinary inputs to one cyclic program. Before the
first extinction both carry arbitrarily many unary symbols as
the program size grows. A single edited write drops exactly
two items and leaves the entire older suffix. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Fifo (line table First)
open Twig (Strike state)
open Willow (Slot)

variable {x : Row} {n k d j : Nat}

theorem smallPeak (n : Nat) : line (program n) [true] n=ones (n+1) := by
  have b : allowed 1 2 := Or.inr (Or.inr ⟨rfl,by decide⟩)
  have e := ((profile n).source b n).2.symm
  rcases twoOrZero (program n) 0 n with u|u
  · rw [u,tape.live,peak] at e
    exact e
  have a := ((profile n).zero b n).mpr u
  have l := (smallEnds n n).mp a
  omega

theorem largePeak (n : Nat) : line (program n) [true,true,true] n=ones (n+3) := by
  rw [(profile n).holds,peak]

theorem shortClock (g : Loaded x (program n) 2) :
    First (run x) (2*n+2) 24483 ∧
    ∀t,emptyAt (run x) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q := by
  have b : allowed 1 2 := Or.inr (Or.inr ⟨rfl,by decide⟩)
  have c := g.clockStart (profile n) b (by decide) (smallEnds n)
  rw [show (program n).size=2*n+2 by rfl,show 2*n+1-(2*n+2)=0 by omega,Nat.mul_zero,Nat.zero_add] at c
  refine ⟨c,fun t => ?_⟩
  rw [g.exhaustion (profile n) b]
  apply exists_congr
  intro q
  exact and_congr_right (fun _ => smallEnds n q)

theorem changes (g : Loaded x (program n) 3) (v : Strike d j) (k t : Nat) :
    emptyAt (veto x k d j) 0 t ↔ table (program n) k=[true,true] ∧
      ∃q,t=anchor q+65 ∧ k+wait n k≤q := by
  rcases (profile n).balance k with e|e
  · exact (afterWrite g v e.1 t).trans (and_iff_right e.1).symm
  exact iff_of_false (afterDeletion g v e.1 t) (fun z => by rw [e.1] at z;simp at z)

theorem experiment (n : Nat) :
    ∃e : Encoding,
      (let x := e.row [true]
       Loaded x (program n) 2 ∧ read (height n) (run x) n=ones (n+1) ∧
       First (run x) (2*n+2) 24483 ∧
       ∀t,emptyAt (run x) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q) ∧
      (let x := e.row [true,true,true]
       Loaded x (program n) 3 ∧ read (height n) (run x) n=ones (n+3) ∧
       Cyclic (run x) 0 (period*(2*n+2)) ∧ (∀t,¬emptyAt (run x) 0 t) ∧
       ∀k d j,Strike d j →
         read (height n) (veto x k d j) (k+1)=ones (height n k+1) ∧
         (∀t,emptyAt (veto x k d j) 0 t ↔ table (program n) k=[true,true] ∧
           ∃q,t=anchor q+65 ∧ k+wait n k≤q)) := by
  obtain ⟨e,g⟩ := installation (program n)
  have a : Loaded (e.row [true]) (program n) 2 := g _
  have b : Loaded (e.row [true,true,true]) (program n) 3 := g _
  have c : allowed 1 2 := Or.inr (Or.inr ⟨rfl,by decide⟩)
  have u : allowed 1 3 := Or.inr (Or.inl rfl)
  exact ⟨e,⟨a,(a.all (profile n) c n).trans (smallPeak n),shortClock a⟩,
    b,(b.all (profile n) u n).trans (largePeak n),b.renew.1,b.renew.2,
    fun k _ _ v => ⟨b.kept (profile n) v k,changes b v k⟩⟩

end Rule30.HiddenTile.Ivy.Count.Peak

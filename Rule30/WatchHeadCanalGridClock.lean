import Rule30.WatchHeadCanalGridVisits

/-! A common upper clock, unchanged by every independent data
cell, gives the literal raw header 011 on a period of two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)
open Latch (translate)
open Fast (Clock Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def bottom (m : Nat) : Int := 7-41*↑(13*(unit m+m)+5:Nat)

theorem lead (n : Nat) : Lower field (7-41*↑n) (8+n) := by
  induction n with
  | zero =>
    intro j
    rw [field,translate,show 7-41*(↑(0:Nat):Int)-↑j-7=0-↑j by omega,Edge.safe.1]
  | succ n ih =>
    rw [show (7:Int)-41*↑(n+1:Nat)=7-41*↑n-41 by omega]
    exact ih.west

variable (w : Word)

theorem bottomRow : Lower (board w) (bottom w.length) 0 := by
  have h : Lower field (bottom w.length) 0 :=
    (lead (13*(unit w.length+w.length)+5)).phase (by omega)
  intro j
  rw [←h j]
  by_cases e : ∃ i, bottom w.length-↑j=point w.length i
  · obtain ⟨i,r⟩ := e
    have p : w.length≤i := by unfold bottom point time at r;omega
    rw [r,letter,intact,List.getElem?_eq_none p]
    rfl
  exact plain _ _ (fun i g => e ⟨i,g⟩)

theorem top : Top (board w) 19 11 := by
  intro i
  rw [plain _ _ (by intro j;unfold point;omega),field,translate,
    show 19+↑i-7=(12:Int)+↑i by omega]
  exact Edge.upperSource i

def sender : Clock where
  x := board w
  d := 19
  P := 2
  E := launch 0 (input w)
  B := fun j => witness (bottom w.length) 19 (2^(1+j))
  H := Top.returns (k:=0) (top w) (by decide +kernel)
  L := by
    intro j
    have h := (bottomRow w).changed 19 (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk 11 1).testBit (1+i.val))=Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  congr 1
  funext i
  rw [←(top w).run 1 (1+i.val)]
  change frame (board w) 1 (19+1+↑i.val)=_
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid

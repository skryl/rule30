import Rule30.TrackChimeFrostFlightStencilBell

/-! Only an adjacent pair at each inquiry. No depth stream
or parity latches serve as input. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def look (x : Row) (k i n : Nat) := readPair (pairAt x i n k)
def direct (i n : Nat) (b : Bool) := n+(if b then 4 else 2)*unitAt i
def slot (P : CTS.Program) (i : Nat) (b : Bool) := Snap.app P (cursor P i) (some b)

variable {w u : Word} {i n : Nat} {b : Bool}

theorem literal (x : Row) (k i n : Nat) :
    let t := instant i n k
    let a := Stencil.receiver i t
    look x k i n=
      if run x t (a+1) then none else some (!run x t a) := rfl

theorem follows (g : Online.At w i u n) (k : Nat) : look (seed w) k i n=u.head? :=
  Stencil.pairLaw g _

theorem delta (i n : Nat) (b : Bool) :
    direct i n b=n+Online.gapAt i [b] := by
  rw [direct,Online.gapAt,Nat.pow_add,unitAt]
  cases b <;> simp [Snap.depth] <;> omega

theorem bare (g : Online.At w i (b::u) n) :
    Online.At w (i+1) u (direct i n b) := by
  obtain ⟨_,_,_,_,e⟩ := stamp w n
  rw [delta]
  exact (Online.bare g ((e _).2.mpr rfl)).2

theorem ready (i n : Nat) (b : Bool) : instant i n 0<direct i n b := by
  have := (Stencil.limits i).2.2
  rw [instant,Nat.mul_zero,Nat.add_zero,direct]
  cases b <;> simp <;> omega

theorem periodStep (P : CTS.Program) (w : Word) (i : Nat)
    (e : (line P w i).head?=some b) :
    spacing P w (i+1)=spacing P w i*8^(slot P i b).length := by
  obtain ⟨a,v,h⟩ := List.exists_cons_of_ne_nil (show line P w i≠[] by
    intro y;rw [y] at e;contradiction)
  rw [h,List.head?_cons] at e
  cases e
  have t : line P w (i+1)=v++slot P i b := by
    rw [HiddenTile.Ivy.Fifo.tick,h]
    cases b <;> simp [slot,Snap.app,HiddenTile.Ivy.Fifo.takeOne,HiddenTile.Ivy.Fifo.table]
  rw [spacing,spacing,t,h,Drum.tail,Drum.tail,List.length_append,List.length_cons,
    Nat.pow_add,Nat.pow_succ,stretched]
  ac_rfl

theorem selected (P : CTS.Program) (w : Word) (i : Nat)
    (e : (line P w i).head?=some b) :
    Online.start P w (i+1)=direct i (Online.start P w i) b+
      Snap.pack (slot P i b)*spacing P w i := by
  have z : line P w i≠[] := by intro y;rw [y] at e;contradiction
  have a : age w+Online.start P w i=date P w i := Online.atStart P w i
  have t : age w+Online.start P w (i+1)=date P w (i+1) := Online.atStart P w (i+1)
  rw [Flight.step _ _ _ z,order,send,e] at t
  rw [delta,Online.gapAt,List.head?_cons,slot]
  omega

end Rule30.TrackChime.Frost.Flight.Point

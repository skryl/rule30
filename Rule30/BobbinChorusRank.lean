import Rule30.BobbinChorusArrival

/-! Every delay reaches the same entire moving row. Hence each tap displacement is independent of the delay. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def lag (r : Nat) := (pin-(carrier 0).tap r).toNat

theorem same (m n : Nat) :
    frame (carrier m).x (due m) = frame (carrier n).x (due n) := by
  change frame (Crossing.load m true true) _=frame (Crossing.load n true true) _
  funext j
  by_cases h : pin≤j
  · rw [show j=pin+↑(j-pin).toNat by omega,Crossing.atDue,Crossing.atDue]
  rw [frame,frame,
    show j+↑(due m)=Crossing.base m-↑(pin-j).toNat by unfold Crossing.base;omega,
    show j+↑(due n)=Crossing.base n-↑(pin-j).toNat by unfold Crossing.base;omega,
    Crossing.lower,Crossing.lower]

theorem shifted (n r : Nat) :
    Rightmost (frame (frame (carrier 0).x (due 0)) (Pin.rate*2^r))
      (frame (carrier 0).x (due 0)) ((carrier n).tap r) := by
  have h := Ruler.front ((carrier n).change r) (due n)
  rw [Clock.row,←Ruler.add,Nat.add_comm,Ruler.add,same n 0] at h
  exact h

theorem commonTap (n r : Nat) : (carrier n).tap r=(carrier 0).tap r :=
  (shifted n r).unique (shifted 0 r)

theorem bound (r : Nat) : (carrier 0).tap (4+r)≤pin-↑r := by
  induction r with
  | zero =>
    rw [Nat.add_zero,Echo.carrier,Crossing.tapped,Int.natCast_zero,Int.sub_zero]
    exact Int.le_refl _
  | succ r ih =>
    have := (carrier 0).decrease (4+r)
    rw [←Nat.add_assoc]
    omega

theorem reach (h : 4≤r) : r≤4+lag r ∧ (carrier n).tap r=Echo.front (lag r) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have := bound u
  rw [commonTap]
  unfold lag Echo.front
  omega

theorem strict (l : 4≤j) (h : j<k) : lag j<lag k := by
  have f := (carrier 0).decreasing h
  rw [(reach (n:=0) l).2,(reach (n:=0) (r:=k) (by omega)).2] at f
  unfold Echo.front at f
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus

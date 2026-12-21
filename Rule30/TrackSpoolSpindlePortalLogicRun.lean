import Rule30.TrackSpoolSpindlePortalLogic

/-!
The two literals in the nine-tick gate are the same physical
operands that are read and updated by the repeated 64-tick
conditional operation. The branch signal is the generated cell
at relative ray −1 one tick after that strobe.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Logic

theorem bits (a b c h : Bool) :
    ∀i : Fin 19,(word a b c h).testBit i.val=
      if i.val=0 then c else if i.val=1 then b else if i.val=2 then a
      else if i.val<15 then false else if i.val<17 then true
      else if i.val=17 then false else !h := by
  cases a <;> cases b <;> cases c <;> cases h <;> decide +kernel

end Logic

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

variable {s k r m : Nat} {a : Bool} {v : List Op}

theorem window (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (w : value r s=2*m) :
    let y := stage v a r s
    Packet.Has y (-17) 19 (Logic.word (lo 1 y) (hi 1 y) (y (-17)) (decide (s=15*k))) := by
  have u : Fits v 1 := by rw [Fits,adjacent.1];unfold budget;omega
  obtain ⟨b,_,_,c⟩ := routed h e l u (m:=m) w
  have f := line h r e l
  have z := f.2
  rw [f.1,Bool.false_or] at z
  dsimp only
  intro i p
  have g := Logic.bits (lo 1 (stage v a r s)) (hi 1 (stage v a r s))
    (stage v a r s (-17)) (decide (s=15*k)) ⟨i,p⟩
  simp only [lo,hi,adjacent.1,show 1+1=2 by decide,adjacent.2] at g ⊢
  rw [g]
  split
  · subst i;rfl
  split
  · subst i;rfl
  split
  · subst i;rfl
  split
  · exact (c _ (by rw [adjacent.1];omega) (by omega)).symm
  split
  · have j : i=15 ∨ i=16 := by omega
    rcases j with rfl|rfl
    · exact b.1.symm
    exact b.2.symm
  split
  · subst i;exact f.1.symm
  rw [show i=18 by omega,show (-17:Int)+↑(18:Nat)=1 by decide,z]
  by_cases p : s=15*k
  · simp [p]
  simp [p,show s<15*k by omega]

theorem logic (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (w : value r s=2*m) :
    let y := stage v a r s
    let entered := decide (s=15*k)
    let low := lo 1 y
    let high := hi 1 y
    let cell := y (-17)
    let out := localAt v a r (visit s+9) (-17)
    Signal.emitted y=entered ∧
    localAt v a r (visit s+8) (-16)=(low ^^ high) ∧
    localAt v a r (visit s+8) (-15)=(low ^^ (!entered)) ∧
    out=Logic.gate low high cell entered ∧
    Signal.trial y 8 (-17)=Logic.gate low high cell (!entered) ∧
    (Signal.trial y 8 (-17)≠out ↔ low=high) := by
  have z := window h e l w
  dsimp only
  rw [Signal.emitted,later,←later v a r s 8,←later v a r s 9]
  exact ⟨(release h r e l).1,(Logic.showMiddle z).2.1,(Logic.showMiddle z).2.2,
    Logic.result z,Logic.effect z⟩

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

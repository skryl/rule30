import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortForever

/-! For a conditional unit increment, changing only the common-date
command flips the low arithmetic result 632 ticks later. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
variable {x : Row} {n m : Nat} {s : RingScan.Tape}

def delayed (m : Nat) :=
  advance ((Checker.active true).take 4) (advance (ring 628) (preset m true false))

theorem resultBit : ∀m : Fin 16,(delayed m.val).testBit 6=low m.val := by decide +kernel

theorem correct (m : Nat) : (delayed m).testBit 6=low m := by
  have u := resultBit ⟨m%16,by omega⟩
  dsimp only [delayed,preset,packet,base,phase,pass] at u ⊢
  rw [show (120*(m%16)+120*Bool.toNat false)%128=(120*m+120*Bool.toNat false)%128 by omega,
    show low (m%16)=low m by unfold low;congr 2;omega] at u
  exact u

def Later (x : Row) (n : Nat) :=
  Shows x n (ring 628) ∧ Shows (frame x 628) n ((Checker.active true).take 4)

theorem waiting (h : Output x n (code 1 m true)) :
    Later (frame x (date (code 1 m false)+4)) n := by
  have t : date (code 1 m true)=date (code 1 m false)+4+628 := by
    rw [(encoding _ _ _).2.2,(encoding _ _ _).2.2]
    simp [lag,copies];omega
  have g := Dial.split (code 1 m false)
  constructor
  · intro i v
    simp only [ring,List.length_map,List.length_range] at v
    simp only [ring,List.getElem_map,List.getElem_range]
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (h.quiet _ (by omega)).trans
      (by unfold turn;rw [show (date (code 1 m false)+4+i)%2=(1+i)%2 by omega])
  rw [←Ruler.add,←t]
  have f := h.active
  rw [(encoding _ _ _).1] at f
  intro i d
  rw [List.getElem_take]
  exact f _ (by rw [List.length_take] at d;omega)

theorem Later.changed (h : Later x n) : Later (set x n false) n := by
  have p (i : Int) (l : -↑n<i) : set x n false i=x i := if_neg (by omega)
  have q (i : Nat) (j : Int) (l : -↑n<j) : frame (set x n false) i j=frame x i j :=
    Ruler.same (a:= -↑n+1) (fun _ g => p _ (by omega)) _ _ (by omega)
  constructor
  · intro i l
    rw [Quad.Pulse.Beat.Toggle.trit,q _ _ (by omega),q _ _ (by omega)]
    exact h.1 i l
  intro i l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,q _ _ (by omega),q _ _ (by omega),Ruler.add]
  exact h.2 i l

theorem delayedBit (h : Window x n m true) (g : Later x n) :
    frame (set x n false) 632 (-↑(n+6:Nat))=low m := by
  have b : Strip (set x n false) n 13 (preset m true false) := by
    intro i l
    change set x n false (-↑(n+i:Nat))=(preset m true false).testBit i
    rw [set,HiddenTile.Relay.put,preset,Nat.testBit_xor]
    by_cases e : i=0
    · subst i
      rw [if_pos (by omega),(rules m true false).1]
      decide
    have z : (1:Nat).testBit i=false := by
      rw [show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
      simp [e,Ne.symm e]
    have u : x (-↑(n+i:Nat))=(packet m true).testBit i := h.1 i l
    rw [if_neg (by omega),u,if_neg (by decide),z,Bool.xor_false]
  have p := b.apply g.changed.1
  rw [show (ring 628).length=628 by simp [ring]] at p
  have e := p.apply g.changed.2
  rw [←Ruler.add,show ((Checker.active true).take 4).length=4 by decide] at e
  exact (e 6 (by decide)).trans (correct m)

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim

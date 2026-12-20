import Rule30.LampStopCarrier29MeterBranch
import Rule30.LampStopCarrier29MeterCarry

/-! Exact action on the selected 64-unit digit, with no earlier contamination of the target. -/
namespace Rule30.LampStop.Carrier29.Meter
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
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

private theorem first : (sweep 1856)%2^20=262145 := by decide +kernel
private theorem second : (sweep 3712)%2^20=1 := by decide +kernel

private theorem entry {j t v : Nat} (l : j<20) (h : (sweep t)%2^20=v) :
    turn t seed j=v.testBit j := by
  rw [packed _ _ (by omega),←h,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem sixty_four : tap 6=18 := by
  apply index_of
  · intro j
    exact (entry (j:=j.val) (by omega) first).trans
      ((show ∀j : Fin 18,(262145:Nat).testBit j.val=seed j.val by decide +kernel) j)
  · exact (entry (j:=18) (by decide) first).trans (by decide)
  · decide

private theorem bounded {i j : Nat} (f : ∀z : Fin j, turn (29*2^i) seed z.val=seed z.val) :
    j≤tap i := by
  rw [←state] at f
  by_cases g : j≤meter.tap i
  · exact g
  have u := f ⟨meter.tap i,by omega⟩
  change mask (meter.state (2^i)) (meter.tap i)=seed (meter.tap i) at u
  rw [mask,meter.high] at u
  exact False.elim ((by decide : ∀b : Bool,(true ^^ b)≠b) _ u)

theorem clear : tap 6+1<tap (6+1) := by
  have f : ∀j : Fin 20, turn (29*2^7) seed j.val=seed j.val :=
    fun j => (entry (j:=j.val) (by omega) second).trans
      ((show ∀j : Fin 20,(1:Nat).testBit j.val=seed j.val by decide +kernel) j)
  exact Nat.lt_of_lt_of_le (by rw [sixty_four]; decide) (bounded f)

theorem intact (b : Bool) (k : Nat) : value 6 (2^6*k) b=b := by
  have g : 2^6*k=2^6*(k%2)+2^(6+1)*(k/2) := by omega
  rw [value_residue clear g,value,sixty_four,
    show (18:Nat)+1=19 by decide,pattern,decide_eq_false (by omega),Bool.xor_false]
  have f : k%2=0 ∨ k%2=1 := by omega
  rcases f with a|a
  · rw [a,Nat.mul_zero,turn,id_eq,seed,decide_eq_false (by decide),Bool.xor_false]
  · rw [a,show 29*(2^6*1)=1856 by decide,entry (by decide) first,
      show (262145:Nat).testBit 19=false by decide,Bool.xor_false]

variable {x : Row} {n k : Nat} {v : List Bool}

theorem joint {i : Nat} (b : Bool) (h : Contact x n i (2^i*k)) (l : tap i=18)
    (p : x (sink n i)=b) :
    x (sink n i)=b ∧ frame x 1 (-↑n)=false ∧
    (∀s,Packet.select x n false s=(if s= -↑n then true else frame x 1 s)) ∧
    frame x 11 (sink n i)=(b ^^ decide (k%2=1)) ∧
    frame (Packet.select x n false) 10 (sink n i)=(!b) := by
  have d := h.signal (Nat.le_refl _)
  have c := h.even (m:=6) (Nat.le_refl _) l
  refine ⟨p,d.1,d.2,?_⟩
  rw [c.1,c.2,p,show decide ((6:Nat)%2=0)=true by decide]
  cases b <;> cases decide (k%2=1) <;> exact ⟨rfl,rfl⟩

theorem write64 (b : Bool) (h : v.count true=64*k) :
    let w := pad 6 v
    let z := frame (load v 6 b) (date w)
    let n := port w
    let r := target v 6
    let y := Packet.select z n false
    z r=b ∧ frame z 1 (-↑n)=false ∧
    (∀s,y s=(if s= -↑n then true else frame z 1 s)) ∧
    frame z 11 r=(b ^^ decide (k%2=1)) ∧ frame y 10 r=(!b) := by
  have e : v.count true=2^6*k := h
  have a := seen v 6 b
  have g := payload v 6 b
  rw [e] at a g
  rw [intact] at g
  exact joint b a sixty_four g

end Rule30.LampStop.Carrier29.Meter

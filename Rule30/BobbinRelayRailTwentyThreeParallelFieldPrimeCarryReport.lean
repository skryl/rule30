import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryObserve

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
The word 111101 eventually appears on six fixed cells. Its first time
uniquely determines the original pulse count. In particular no alignment
promise that the count is a multiple of six is needed.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

namespace Slots

def detector (n : Nat) : Detector :=
  ⟨-(n:Int)-46,[true,true,true,true,false,true],by decide⟩

theorem detected (x : Tape) (n t : Nat) :
    (detector n).fires (Rule30.run (RingScan.row x) t) ↔ Event x n t := by
  have w : ∀i : Fin 6,(detector 0).pattern.get ⟨5-i.val,by
      change 5-i.val<6;omega⟩=Nat.testBit 61 i.val := by decide +kernel
  constructor
  · intro h i
    have z := h ⟨5-i.val,by change 5-i.val<6;omega⟩
    change Rule30.run _ _ ((-(n:Int)-46)+↑(5-i.val:Nat))=(detector 0).pattern.get _ at z
    rw [show -(n:Int)-46+↑(5-i.val:Nat)=(t:Int)-↑(n+41+t+i.val:Nat) by omega,
      sample,w i] at z
    exact z
  · intro h i
    have g : i.val<6 := i.isLt
    let r : Fin 6 := ⟨5-i.val,by omega⟩
    have z := h r
    have e : i=⟨5-r.val,by change 5-r.val<6;omega⟩ := by
      apply Fin.ext
      change i.val=5-r.val
      unfold r
      simp
      omega
    rw [e]
    change Rule30.run _ _ ((-(n:Int)-46)+↑(5-r.val:Nat))=(detector 0).pattern.get _
    rw [show -(n:Int)-46+↑(5-r.val:Nat)=(t:Int)-↑(n+41+t+r.val:Nat) by omega,
      sample,w r]
    exact z

theorem later (x : Tape) (n j t : Nat) :
    Event x n (240*j+t) ↔ Event (steps x (240*j)) (n+240*j) t := by
  rw [Event,Event,steps_add,show n+41+(240*j+t)=n+240*j+41+t by omega]



def date (i : Nat) := 240*(i/6)+offset (parity (i/6)) (i%6)

theorem thenWord (hn : 2≤n) (h : AtPlate x n i false) (l : t≤date i) :
    Event x n t ↔ t=date i := by
  by_cases g : t<240*(i/6)
  · have e := arrival hn h (show 6*(t/240)≤i by omega)
    rw [show t=240*(t/240)+t%240 by omega,later]
    exact iff_of_false (quiet e (by omega) (by omega)) (by unfold date;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  have e := divide hn h
  unfold date at l ⊢
  rw [later,arrive (by omega) e (by omega) (by omega)]
  omega

theorem first (hn : 2≤n) (h : AtPlate x n i false) :
    (detector n).fires (Rule30.run (RingScan.row x) (date i)) ∧
    ∀t<date i,¬(detector n).fires (Rule30.run (RingScan.row x) t) := by
  constructor
  · rw [detected,thenWord hn h (Nat.le_refl _)]
  intro t l
  rw [detected,thenWord hn h (by omega)]
  omega

theorem bound (i : Nat) : 240*(i/6)+87≤date i ∧ date i≤240*(i/6)+306 := by
  have e := small (parity (i/6)) ⟨i%6,by omega⟩
  dsimp only at e
  unfold date
  omega

theorem quotient (i : Nat) : (date i-87)/240=i/6 := by
  have e := bound i
  omega

theorem injective (e : date i=date j) : i=j := by
  have h : i/6=j/6 := by rw [←quotient i,←quotient j,e]
  unfold date at e
  rw [h] at e
  have d := distinct _ _ ⟨i%6,by omega⟩ ⟨j%6,by omega⟩ (Nat.add_left_cancel e)
  have y := congrArg Fin.val d.2
  dsimp only at y
  omega

end Slots

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

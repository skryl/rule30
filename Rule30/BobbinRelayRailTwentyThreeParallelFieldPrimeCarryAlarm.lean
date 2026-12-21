import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryStation
import Rule30.Simulation

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Exactly 6q incoming pulses give a first stationary report at tick 240q+220.
The same six cells are observed on every tick, beginning at time zero.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def detector (n : Nat) : Detector :=
  ⟨-(n:Int)-85,[false,false,false,false,true,false],by decide⟩

theorem sample (x : Tape) (t r : Nat) :
    Rule30.run (RingScan.row x) t (↑t-↑r)=steps x t r := by
  have g := congrFun (RingScan.run_eq x t) r
  simpa only [atTime,Cascade.frame,Int.zero_add] using g

theorem detected (x : Tape) (n t : Nat) :
    (detector n).fires (Rule30.run (RingScan.row x) t) ↔ Event x n t := by
  have w : ∀i : Fin 6,(detector 0).pattern.get ⟨5-i.val,by
      change 5-i.val<6;omega⟩=Nat.testBit 2 i.val := by decide +kernel
  constructor
  · intro h i
    have z := h ⟨5-i.val,by change 5-i.val<6;omega⟩
    change Rule30.run _ _ ((-(n:Int)-85)+↑(5-i.val:Nat))=(detector 0).pattern.get _ at z
    rw [show -(n:Int)-85+↑(5-i.val:Nat)=(t:Int)-↑(n+80+t+i.val:Nat) by omega,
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
    change Rule30.run _ _ ((-(n:Int)-85)+↑(5-r.val:Nat))=(detector 0).pattern.get _
    rw [show -(n:Int)-85+↑(5-r.val:Nat)=(t:Int)-↑(n+80+t+r.val:Nat) by omega,
      sample,w r]
    exact z

theorem later (x : Tape) (n j t : Nat) :
    Event x n (240*j+t) ↔ Event (steps x (240*j)) (n+240*j) t := by
  rw [Event,Event,steps_add,show n+80+(240*j+t)=n+240*j+80+t by omega]

theorem answer (hn : 2≤n) (h : AtPlate x n (6*k) false) (l : t≤240*k+220) :
    Event x n t ↔ t=240*k+220 := by
  obtain ⟨j,u,d,r⟩ : ∃j u, t=240*j+u ∧ u<240 := ⟨t/240,t%240,by omega,by omega⟩
  have e := arrival hn h (show 6*j≤6*k by omega)
  rw [d,later]
  by_cases a : j=k
  · subst j
    rw [Nat.sub_self] at e
    rw [exhausted (by omega) e (by omega)]
    omega
  exact iff_of_false (quiet e (by omega) r) (by omega)

theorem first (hn : 2≤n) (h : AtPlate x n (6*k) false) :
    (detector n).fires (Rule30.run (RingScan.row x) (240*k+220)) ∧
    ∀t<240*k+220,¬(detector n).fires (Rule30.run (RingScan.row x) t) := by
  constructor
  · rw [detected,answer hn h (Nat.le_refl _)]
  intro t l
  rw [detected,answer hn h (by omega)]
  omega

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

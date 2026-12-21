import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryUse
import Rule30.BobbinLogicTailPrimeRotorRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
The first eleven outgoing trits are the pulse prefix in either case. The
controlled raw bit at local tick nine chooses the last trit. This module
checks the local inputs directly on the ordinary board.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

open Rotor (roll rolled)

def trit (a b : Bool) : Carry := if a then hot else if b then warm else cold
def source (b : Bool) := Horizon.encode (prolonged (!b))
def wordAt (b : Bool) (t : Nat) := roll 14 0x3e28 (source b) t

theorem aperture : ∀b,
    let v := wordAt b 9
    v.testBit 13=true ∧ v.testBit 12=false ∧ v.testBit 11=false ∧
    v.testBit 10=b ∧ v.testBit 9=true := by decide +kernel

theorem prefixNine : ∀b, ∀t : Fin 9,
    let v := wordAt b t.val
    trit (v.testBit 13) (v.testBit 12)=(history.reverse)[t.val]'(by
      change t.val<12;omega) := by decide +kernel

theorem gate (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) (l : t≤9) :
    Window (steps x (useTick i j+t)) (position n i j) 14
      (wordAt (parity (i/6)) t).testBit := by
  obtain ⟨m,d⟩ := ready hn h j
  have g := (Horizon.exact_word _).mpr m.future
  have v : ∀b,(prolonged b).length≥12 := by decide +kernel
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_trans l (show 9≤(prolonged (!parity (i/6))).length by
    have p := v (!parity (i/6));omega))
  rw [e] at g
  have z : Window (steps x (useTick i j)) (position n i j) 14 (Nat.testBit 0x3e28) := by
    have p : ∀r : Fin 14,stock r.val=Nat.testBit 0x3e28 r.val := by decide +kernel
    exact fun r hr => (congrFun d r).trans (p ⟨r,hr⟩)
  rw [steps_add]
  exact rolled (by decide : 2≤14) z g.split.1

theorem cell (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) (l : t≤9) (hr : r<14) :
    Rule30.run (RingScan.row x) (useTick i j+t) (site n i j+1+↑t-↑r)=
      (wordAt (parity (i/6)) t).testBit r := by
  rw [location,show (↑(useTick i j)-↑(position n i j)-1+1+↑t-↑r:Int)=
      ↑(useTick i j+t:Nat)-↑(position n i j+r:Nat) by omega,sample]
  exact gate hn h j l r hr

def Pattern (y : Row) (z : Int) (b : Bool) : Prop :=
  y (z-3)=true ∧ y (z-2)=false ∧ y (z-1)=false ∧ y z=b ∧ y (z+1)=true

theorem inputs (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) :
    Pattern (Rule30.run (RingScan.row x) (useTick i j+9)) (site n i j) (parity (i/6)) := by
  have p := fun r => cell (r:=r) hn h j (Nat.le_refl 9)
  let z := site n i j
  have a := p (r:=13) (by decide)
  have b := p (r:=12) (by decide)
  have c := p (r:=11) (by decide)
  have d := p (r:=10) (by decide)
  have e := p (r:=9) (by decide)
  rw [show site n i j+1+↑(9:Nat)-↑(13:Nat)=z-3 by omega] at a
  rw [show site n i j+1+↑(9:Nat)-↑(12:Nat)=z-2 by omega] at b
  rw [show site n i j+1+↑(9:Nat)-↑(11:Nat)=z-1 by omega] at c
  rw [show site n i j+1+↑(9:Nat)-↑(10:Nat)=z by omega] at d
  rw [show site n i j+1+↑(9:Nat)-↑(9:Nat)=z+1 by omega] at e
  obtain ⟨a',b',c',d',e'⟩ := aperture (parity (i/6))
  exact ⟨a.trans a',b.trans b',c.trans c',d.trans d',e.trans e'⟩

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

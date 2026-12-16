import Rule30.PentaMatchTaps
import Rule30.PentaVeilFace

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def input (b : Bool) : Word := [!b,b]
def phase (b : Bool) : Nat := if b then 16 else 18

def key (b : Bool) : Veil.Key := Veil.mask q 2 (phase b)
def value (b : Bool) : Nat → Bool
  | 0 => !b
  | 1 => b
  | 2 => false
  | _ => !b

private theorem read (b : Bool) (i : Fin 4) (x : Nat)
    (h : Queue.Fast.Film.Checks (0x36000000000 >>> (39-dist i.val)) 42 16
      (32*(phase b+Veil.off 2 i.val)) x) (z : x.testBit 0=value b i.val) :
    key b i.val=value b i.val := by
  let k := 39-dist i.val
  have a : -39+(k:Int)= -↑(dist i.val) := by
    have v : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
    unfold k;omega
  have e := (reference k).run (32*(phase b+Veil.off 2 i.val)) 0
  rw [Int.natCast_zero,Int.add_zero,a,Queue.Fast.Film.verify h,z] at e
  rw [key,Veil.mask,taps i,←Nat.zero_add (phase b+_),←q.offset,stepSize]
  exact e

theorem masks (b : Bool) (i : Fin 4) : key b i.val=value b i.val := by
  rcases i with ⟨_|_|_|_|i,h⟩ <;> cases b

  · exact read false 0 0x3606b (by decide +kernel) rfl
  · exact read true 0 0x3606a (by decide +kernel) rfl
  · exact read false 1 0xd81aca2 (by decide +kernel) rfl
  · exact read true 1 0xd81abc7 (by decide +kernel) rfl
  · exact read false 2 0x1b03594416 (by decide +kernel) rfl
  · exact read true 2 0x1b03578e64 (by decide +kernel) rfl
  · exact read false 3 0x3606b2882c5 (by decide +kernel) rfl
  · exact read true 3 0x3606af1cc94 (by decide +kernel) rfl
  all_goals omega

theorem fitted (b : Bool) : Veil.install q (input b)=phase b := by
  have a : Veil.mask q 2 0 0=false := (Veil.kept q 2 0 0 1 (by decide)).symm.trans (masks true 0)
  have c : Veil.mask q 2 0 1=false := by
    have e : (!Veil.mask q 2 0 1)=true := (Veil.turn q 2 0 1).symm.trans (masks true 1)
    simpa using e
  have d : Veil.mask q 2 2 1=true := by
    have e : (!Veil.mask q 2 2 1)=false := (Veil.turn q 2 2 1).symm.trans (masks false 1)
    simpa using e
  change Veil.fit q (input b) 2=_
  have e : (input b).length=2 := rfl
  have f : (input b).getD 0 false=(!b) := rfl
  have g : (input b).getD 1 false=b := rfl
  simp only [Veil.fit,e,f,g,a]
  cases b
  · change (if Veil.mask q 2 2 1=false then _ else _)=_
    rw [d,if_neg (by decide)]
    rfl
  change (if Veil.mask q 2 0 1=true then _ else _)=_
  rw [c,if_neg (by decide)]
  rfl

end Rule30.Penta.Match

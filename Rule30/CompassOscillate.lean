import Rule30.CompassTravel
import Rule30.CompassHueChange
import Rule30.CompassHop

/-!
A Boolean function of the three free bits following an eastward
signal must keep changing, on every possible wake. Runs of ones
last at most two samples and runs of zeros at most ten samples.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases
open Ruler
open Center.Reverse renaming word → grab

def color (x : Row) (b : Int) := (0xb8:Nat).testBit (grab x (b+5) 3)
def read (x : Row) (b : Int) (i : Nat) :=
  color (frame x (10*i)) (b-9*i)

variable {x : Row} {b : Int} {t w k f s : Nat}

theorem Mem.after (v : Mem s (grab x (b+5) w)) (a : Lane .right x t b) :
    Mem (Cases.hop s w) (grab (frame x 10) (b-9+5) w) := by
  have h : Fits x (b-9) 14 9043 := (Leg.entry (l:=.stayRight) a).1
  rw [show b+5=b-9+14 by omega] at v
  exact v.hop h

theorem Mem.reach (a : Lane .right x t b) (le : 3≤w)
    (v : ∀ i≤k, Mem f (grab (frame x (10*i)) (b-9*i+5) 3)) :
    Mem (Cases.reach f w k) (grab (frame x (10*k)) (b-9*k+5) w) := by
  induction k with
  | zero => exact (v 0 (by decide)).select le
  | succ k ih =>
    have h := (ih (fun i hi => v i (by omega))).after (Lane.right a k).1
    rw [←add,show 10*k+10=10*(k+1) by omega,
        show b-9*↑k-9+5=b-9*↑(k+1:Nat)+5 by omega] at h
    exact h.inter ((v (k+1) (Nat.le_refl _)).select le)

theorem off (a : Lane .right x t b) : ∃ i≤2, read x b i=false := by
  apply Classical.byContradiction
  intro e
  have v := Mem.reach (k:=2) (f:=0xb8) a (by decide : 3≤8)
    (fun i hi => (show read x b i=true by cases q : read x b i with | true => rfl | false => exact False.elim (e ⟨i,hi,q⟩)))
  rw [ones,Mem,Nat.zero_testBit] at v
  contradiction

theorem on (a : Lane .right x t b) : ∃ i≤10, read x b i=true := by
  apply Classical.byContradiction
  intro e
  have lowColor (u : Fin 8) : (0xb8:Nat).testBit u.val≠true → (0x47:Nat).testBit u.val=true :=
    by decide +revert +kernel
  have v := Mem.reach (k:=10) (f:=0x47) a (by decide : 3≤17)
    (fun i hi => lowColor ⟨_,Center.Reverse.short _ _ 3⟩ (fun q => e ⟨i,hi,q⟩))
  rw [zeros,Mem,Nat.zero_testBit] at v
  contradiction

theorem shifted (x : Row) (b : Int) (m i : Nat) :
    read (frame x (10*m)) (b-9*m) i=read x b (m+i) := by
  rw [read,read,←add,Nat.mul_add,show b-9*↑m-9*↑i=b-9*↑(m+i:Nat) by omega]

theorem both (a : Lane .right x t b) (m : Nat) (z : Bool) :
    ∃ i≤10, read x b (m+i)=z := by
  have h := (Lane.right a m).1
  cases z
  · obtain ⟨i,le,r⟩ := off h
    exact ⟨i,by omega,(shifted _ _ _ _).symm.trans r⟩
  obtain ⟨i,le,r⟩ := on h
  exact ⟨i,le,(shifted _ _ _ _).symm.trans r⟩

end Rule30.Rotor.Front.Pair.Compass.Cases

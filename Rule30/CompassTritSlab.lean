import Rule30.CompassTritPredicate

/-!
Two ordinary inputs with a common transfer time. Prefix a suffix
starting with two zeros by d+2 ones, then by three zeros. The
edge trit and all d following trits have prescribed values.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Tally (point indexed)
open Sweep (target)

def block (d m : Nat) := point (d+2) m
def tape (d m : Nat) := 8*block d m
def rest (x : Nat) := align (pack x) 0
def left (d x : Nat) := tape d (2*rest x)
def right (d x : Nat) := tape (d+1) (rest x)

theorem stretch (d m : Nat) : block (d+1) m=2*block d m+1 := by
  have f := indexed (d+2+1) m
  rw [Nat.pow_succ',Nat.mul_assoc,←indexed] at f
  unfold block
  rw [show d+1+2=d+2+1 by omega]
  omega

theorem ones (d m : Nat) : block d m%4=3 := by
  induction d with
  | zero =>
    rw [block,point,show 2^(0+2)=4 by decide,Nat.mul_succ];omega
  | succ d ih => rw [stretch];omega

theorem blockValue {m : Nat} (v : valid m) (p : m%4=0) (d : Nat) :
    valid (block d m) ∧ code (block d m)+1=base d*(code m+1) := by
  induction d with
  | zero =>
    have a : block 0 m=4*m+3 := by
      rw [block,point,show 2^(0+2)=4 by decide,Nat.mul_succ];omega
    have b : (4*m+3)/2=2*m+1 := by omega
    have c : (2*m+1)/2=m := by omega
    have e : (4*m+3)%8=3 := by omega
    have f : (2*m+1)%8=1 := by omega
    rw [a,good,split,b,good,split (2*m+1),c,e,f]
    simp [emit,e,f,v,base]
  | succ d ih =>
    have a := ones d m
    have b : (2*block d m+1)%8=7 := by omega
    rw [stretch,good,split,show (2*block d m+1)/2=block d m by omega,radix,
      Nat.mul_assoc,←ih.2]
    simp [emit,b,ih.1];omega

theorem tapeValue {m : Nat} (v : valid m) (p : m%4=0) (d : Nat) :
    valid (tape d m) ∧ code (tape d m)+3=base (d+1)*(code m+1) := by
  let r := block d m
  have a : r%4=3 := ones d m
  have b := blockValue v p d
  change valid (8*r) ∧ code (8*r)+3=base (d+1)*(code m+1)
  have e : (8*r)%8=0 := by omega
  have f : (4*r)%8=4 := by omega
  have g : (2*r)%8=6 := by omega
  rw [good,split,show 8*r/2=4*r by omega,good,split (4*r),show 4*r/2=2*r by omega,
    good,split (2*r),show 2*r/2=r by omega,radix,Nat.mul_assoc,←b.2]
  change valid r ∧ code r+1=_ at b
  simp [emit,e,f,g,b.1,r] <;> omega

theorem suffix (x : Nat) : valid (rest x) ∧ rest x%4=0 ∧ code (rest x)=x := by
  have u := unpack x
  have v := same u.1 0
  exact ⟨v.1,aligned _ _ (by decide),v.2.trans u.2⟩

theorem shifted {m : Nat} (v : valid m) (p : m%4=0) :
    valid (2*m) ∧ 2*m%4=0 ∧ code (2*m)=3*code m := by
  rw [good,split,show 2*m/2=m by omega]
  simp [emit,show 2*m%8=0 by omega,v];omega

end Rule30.Rotor.Front.Pair.Compass.Trit

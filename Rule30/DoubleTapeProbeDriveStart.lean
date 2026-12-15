import Rule30.DoubleTapeProbeDriveZero

/-! Initialize either direction at an arbitrary natural value
below the chosen precision. Only finitely many nonblank cells
are needed. Width is determined by the input and is independent
of the number of future cycles. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
set_option Elab.async false

def load (m : Mode) (b : Bool) (k a : Nat) :=
  row m b (if b then a else radix k-a)

variable {m : Mode} {k a : Nat}

theorem row.support (m : Mode) (b : Bool) (n : Nat) (j : Int)
    (out : j< -6-2*↑(period m*n) ∨ j>22) : row m b n j=false := by
  rcases out with u|u
  · exact ((seed.edge m b).after (period m*n)).2 _ (by omega)
  rw [row,stamp]
  have up : ∀ i>22, seed m b i=false := install.east m b 0 _
  generalize period m*n=t
  induction t generalizing j with
  | zero => rw [Ruler.origin];exact up _ u
  | succ t ih =>
    rw [Ruler.add,Rotor.tick,ih _ u,ih _ (by omega),ih _ (by omega)]
    rfl

theorem load.support (m : Mode) (b : Bool) (k a : Nat) (l : a<radix k)
    (j : Int) (out : j< -6-2*↑(period m*radix k) ∨ j>22) :
    load m b k a j=false := by
  apply row.support
  have bound : (if b then a else radix k-a)≤radix k := by split <;> omega
  have le := Nat.mul_le_mul_left (period m) bound
  omega

theorem load.add (h : m≠alternate) (n : Nat) :
    let z := stamp (load m true k a) m n
    residue z m k=↑((a+n)%radix k) ∧ (Test z m k ↔ (a+n)%radix k=0) := by
  have e : stamp (load m true k a) m n=row m true (a+n) := by
    rw [stamp,load,if_pos rfl,row,row,stamp,stamp,←Ruler.add,Nat.mul_add]
  dsimp only
  rw [e,row.signed h,row.test h,Int.ofNat_emod]
  exact ⟨rfl,Iff.rfl⟩

theorem load.subtract (h : m≠alternate) (l : a<radix k) (n : Nat) (le : n≤a) :
    let z := stamp (load m false k a) m n
    residue z m k=(a-n:Nat) ∧ (Test z m k ↔ n=a) := by
  have e : stamp (load m false k a) m n=row m false (radix k-a+n) := by
    rw [stamp,load,if_neg (by decide),row,row,stamp,stamp,←Ruler.add,Nat.mul_add]
  dsimp only
  rw [e,row.signed h,row.test h,if_neg (by decide)]
  have f : -((radix k-a+n:Nat):Int)=↑(a-n:Nat)-(radix k:Int) := by omega
  have q : ((a-n:Nat):Int)%(radix k:Int)=↑(a-n:Nat) := by
    rw [←Int.ofNat_emod,Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,?_⟩
  · rw [f,←Int.sub_emod_emod,Int.emod_self,Int.sub_zero,q]
  by_cases eq : n=a
  · rw [eq,Nat.sub_add_cancel (Nat.le_of_lt l),Nat.mod_self]
    simp
  rw [Nat.mod_eq_of_lt (by omega : radix k-a+n<radix k)]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet

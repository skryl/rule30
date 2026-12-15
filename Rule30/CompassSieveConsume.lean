import Rule30.CompassSieveDrain

/-!
On both branches the complete first and second passes occur before
the meeting. This includes consuming all the work tokens generated
from the original two fields.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word walk)
open Queue.Station (Travel Same)
open Queue (install launch)

theorem excess (n a b : Nat) (u : Word) (l : a≤n) :
    6*work n u a b≤7*target n u.length := by
  have k : 6*capacity n≤6^(n+1)*6^(n+1) := by
    rw [capacity,Nat.mul_left_comm]
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide) _))
  have g : 6*(weight u*fill n (weight u) (a-b))≤target n u.length := by
    rw [Nat.mul_left_comm,target,height,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans List.count_le_length (small _))
      (Nat.le_trans (Nat.mul_le_mul_left _ (fits _ _ _ (by omega))) k)
  unfold work
  omega

theorem spanMiddle (v : Nat) : (middle v).length=432*v+146 := by
  rw [middle,Abacus.middle,Nat.mul_mod_right,List.length_append,Abacus.span,
    show Abacus.fetch source 0=.dec false 2 1 by rfl,Abacus.Op.payload,
    show (Abacus.payload source).length=144 by rfl,
    show (Abacus.trailer source 0 0).length=146 by rfl]
  omega

theorem timeThird (v : Nat) : 216*v≤cost 1 (3*v) := by
  rw [cost,Abacus.size,show Abacus.lap source=24 by rfl,Abacus.middle,List.length_append,
    Abacus.span,show Abacus.fetch source 1=.dec true 3 0 by rfl,Abacus.Op.payload,
    show (Abacus.payload source).length=144 by rfl]
  omega

def steps (n a b : Nat) (u : Word) := bits n u.length+(middle (work n u a b)).length

theorem scope (n a b : Nat) (u : Word) (l : a≤n) :
    steps n a b u+(Abacus.tape source (3*work n u a b)).length<pops n u.length := by
  rw [steps,spanMiddle,Abacus.size,show Abacus.lap source=24 by rfl,pops,last,prep,spanMiddle]
  have := excess n a b u l
  have := timeThird (target n u.length)
  omega

theorem guard (n a b : Nat) (e : b≤a) (l : a≤n) :
    let v := Abacus.tape source (3*work n (mask n) a b)
    let m := steps n a b (mask n)
    let x := localBoard n a b
    ∃ t, Travel table x m t ∧
      Same q (k n) (q.after x t) (install table (3*m) v) ∧
      launch 0 (tape n a b)+t=launch (3*m) v ∧ t<date n b := by
  let u := mask n
  let v := Abacus.tape source (3*work n u a b)
  let m := steps n a b u
  have h := (first _ _ _ u e l).join (lower _)
  have y : Path.word table 0 (tape n a b) m=v := congrArg CTS.Config.tape h.reach
  have d (i : Nat) (g : i<m) : Path.word table 0 (tape n a b) i≠[] := (h.safe _ g).1
  have bnd : m+v.length<pops n u.length := scope n a b u l
  have z : 0+3*(m+v.length)+2≤k n := by change _≤3*pops n u.length+2;omega
  obtain ⟨t,f,w,j⟩ := Path.traverse (preserved n a b) y d z
  rw [Nat.zero_add] at w j
  refine ⟨t,f,w,j,?_⟩
  have c : launch (3*m) v≤2^k n :=
    Nat.le_trans (Queue.range ..).2 (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))
  have o : origin n (mask n) b b≤2^k n := past n b b _ (by omega)
  have i := scheduled n b (by omega)
  change origin n (mask n) b b+date n b=2^(k n+2)+(choose n).offset at i
  rw [Nat.pow_add] at i
  have := Nat.two_pow_pos (k n)
  omega

end Rule30.Rotor.Front.Pair.Compass.Sieve

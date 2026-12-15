import Rule30.CompassAxleSurvey

/-!
Combining the two shifts with the measured time yields the exact
new address. The program slot does not depend on that address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (budget data body launch)
open Pulse (Word)
open ForwardBounce (stage level scale)
open ForwardRhythm (width unit)
open ForwardLocal (rate)

def address (n : Nat) (w : Word) := n+w.length+n+1

theorem factor (d k : Nat) : budget d k=k*budget d 1 := by
  rw [←rate,Nat.mul_one]

theorem power (n : Nat) : 2^(3*n)=8^n := by rw [Nat.pow_mul]

theorem endPower (n : Nat) (w : Word) : scale n w=8^(n+w.length) := by
  rw [scale,level,Queue.limit,←Nat.mul_add,power]

theorem splitCharge (d n : Nat) (w l : Word) :
    budget d (stage n w)+body l*budget d (scale n w)=
      budget d (launch (3*n) (w++l))+budget d (unit n) := by
  rw [stage,Queue.added,Nat.mul_comm _ (body l),ForwardDuet.times,
    ForwardDuet.times,rate]
  unfold scale level unit
  omega

theorem enough (d n : Nat) (w l : Word) (e : l≠[]) :
    4*budget d (scale n w)≤budget d (launch (3*n) (w++l)) := by
  have h : 4≤body l := by
    cases l with
    | nil => contradiction
    | cons => rw [body]; omega
  rw [Queue.added,Nat.mul_comm _ (body l),ForwardDuet.times,rate]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right ..)

theorem scaled (d n : Nat) (w l : Word) (g : 0<n) :
    8^(n-1+w.length)*(8*budget d (launch (3*n) (w++l)))=
      8^(n+w.length+n)*((body (w++l)+1)*budget d 1) := by
  rw [Queue.formula,power,factor,show n+w.length+n=n-1+w.length+1+n by omega,
    Nat.pow_add 8 (n-1+w.length+1),Nat.pow_succ]
  ac_rfl

theorem landing (d n : Nat) (w : Word) :
    budget d (stage (n+1) w)=
      8*(8^n*((body w+1)*budget d 1))+8*(8^n*budget d 1) := by
  rw [stage,Queue.formula,power,ForwardDuet.times,factor,factor d (8^(n+1)),Nat.pow_succ']
  ac_rfl

theorem clock (d n : Nat) : width d (n+1)=64*↑(8^n*budget d 1) := by
  rw [width,unit,power,Nat.pow_succ',factor,Nat.mul_assoc,Int.natCast_mul]
  omega

theorem cycle (d n : Nat) (w l : Word) (e : l≠[]) (g : 0<n) :
    let Q := budget d (scale n w)
    let A := budget d (stage n w)
    let U := budget d (unit n)
    ∃ t, Return (budget d 1) (body l) (512*↑Q) (charge A U Q) t (width d (address n w)) ∧
      budget d (92*scale n w)+t=budget d (stage (address n w) (w++l)) := by
  have k : budget d (scale n w)=8*(8^(n-1+w.length)*budget d 1) := by
    rw [factor,endPower,show n+w.length=(n-1+w.length)+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  have u : (body (w++l)+1)%2=1 := by have := Queue.twice (w++l);omega
  obtain ⟨t,f,h⟩ := cycles (positive d) (splitCharge d n w l) (enough d n w l e) k
    (scaled d n w l g) u
  dsimp only
  rw [address,clock,rate d 92,landing]
  exact ⟨t,f,h⟩

end Rule30.Rotor.Front.Pair.Compass.Axle

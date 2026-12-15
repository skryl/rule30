import Rule30.ForwardLoomLens

/-! Two length-calibrated rates. The second rate toggles a
specified off-schedule sample without changing any legal head. -/
namespace Rule30.ForwardLoom.Lens
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch body)

variable (c : Clock) (i : Nat) (w : List Bool) (gap k : Nat)

def tune := if c.row (launch (3*i) w+gap) (Glass.slot c i) then 2^k else 0

theorem toggle {u : Nat} (g : gap*2^(k+4)=2^(3*i+1)*u) (o : u%2=1) :
    let r := Glass.slot c i
    let t := launch (3*i) w+gap
    c.row (factor (2^k)*t) r=(!c.row t r) := by
  have a : factor (2^k)*gap=gap+2^(3*i+1)*u := by
    rw [factor,Nat.add_mul,Nat.one_mul,←g,Nat.pow_add,Nat.mul_comm (16*2^k),Nat.mul_comm 16]
  let v := 2^k*(body w+1)
  have d : factor (2^k)*(launch (3*i) w+gap)=
      launch (3*i) w+gap+2^(3*i+1)*u+2^(3*i+4)*v := by
    rw [Nat.mul_add,extra,a]
    unfold v
    omega
  dsimp only
  have l := Glass.span c i
  rw [d,c.periodic _ _ _ _ (by omega),Glass.slot,c.stride,o]
  simp

theorem dark {u : Nat} (g : gap*2^(k+4)=2^(3*i+1)*u) (o : u%2=1) :
    let r := Glass.slot c i
    let t := launch (3*i) w+gap
    c.row (factor (tune c i w gap k)*t) r=false := by
  dsimp only [tune]
  split
  · rename_i h
    rw [toggle c i w gap k g o,h];rfl
  rename_i h
  rw [factor,Nat.mul_zero,Nat.add_zero,Nat.one_mul]
  exact Bool.eq_false_iff.mpr h

theorem confirmed {f : Glass.Rule} {i : Nat} (h : Glass.Ready f c i)
    (w : List Bool) (m : Nat) :
    c.row (factor m*launch (3*i) (true::w)) (Glass.slot c i)=true := by
  have a := (ready c m 0 h).atHead true w
  rw [slot,row] at a
  exact congrArg Prod.fst a

end Rule30.ForwardLoom.Lens

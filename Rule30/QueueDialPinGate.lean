import Rule30.QueueDialPinClock

/-! At the shifted report age two raw sites on a common row encode all three outcomes. The clock comparison uses no stored reference bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def focus (j : Nat) (v : Word) := 2^j*(body v+4)

def answer (a b : Bool) : Option Bool :=
  if a then some true else if b then none else some false

def sample (x : Row) (t j : Nat) : Option Bool :=
  answer (run x t (↑t+clock.tap (j+1))) (run x t (↑t+clock.tap (j+2)))

theorem first (j : Nat) (v : Word) :
    frame single (focus j v) (clock.tap (j+1))=decide ((body v/2+2)%2=1) := by
  have z : focus j v=2^(j+1)*(body v/2+2) := by
    rw [focus,Nat.pow_succ,Nat.mul_assoc]
    congr 1;have := twice v;omega
  rw [z,visible]

theorem empty (j : Nat) :
    frame single (focus j []) (clock.tap (j+2))=true := by
  have z : focus j []=2^(j+2)*1 := by rw [focus,body,Nat.pow_add];simp
  rw [z,visible];rfl

theorem low (j : Nat) (u : Word) :
    frame single (focus j (false::u)) (clock.tap (j+2))=false := by
  have z : focus j (false::u)=2^(j+2)*(2+2*body u) := by
    rw [focus,body,Nat.pow_add,Nat.mul_assoc]
    congr 1;simp;omega
  rw [z,visible,decide_eq_false (by omega)]

theorem decode (j : Nat) (v : Word) :
    let row := frame single (focus j v)
    answer (row (clock.tap (j+1))) (row (clock.tap (j+2)))=v.head? := by
  dsimp only
  rw [first]
  cases v with
  | nil => rw [empty];rfl
  | cons b u =>
    cases b
    · rw [low,body,Bool.toNat_false,decide_eq_false (by omega)];rfl
    rw [body,Bool.toNat_true,decide_eq_true (by omega)]
    rfl

def seed (w : Word) := frame single (body w)

theorem physical {w v : Word} {j t : Nat} (e : body w+t=focus j v) :
    sample (seed w) t j=v.head? := by
  have g (k : Nat) : run (seed w) t (↑t+clock.tap k)=frame single (focus j v) (clock.tap k) := by
    rw [←e,Ruler.add,Int.add_comm (t:Int)]
    rfl
  rw [sample,g,g]
  exact decode j v

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin

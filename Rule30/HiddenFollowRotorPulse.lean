import Rule30.HiddenFollowRotor

/-!
At a plate boundary the seven non-reference starts collapse to two
standard pulse types. A finite cone proves the full contact, including
the absence of any earlier departure from the clock on that boundary.
-/
namespace Rule30.HiddenFollow.Phase.Rotor
open HiddenTile
open HiddenTile.Relay (evolve)
open Ruler (frame)
open Bridge (Arrival)

def rest : Mem := ⟨false,false,true⟩

def Mem.payload (m : Mem) := m.a || !m.b
def Mem.state (m : Mem) := if m.payload then State.high else State.base
def Mem.delay (m : Mem) := if m.payload then 1136 else 1144
def Mem.deck (m : Mem) := 2^345*m.core + body false 24 % 2^345
def Mem.field (m : Mem) := 2^837*(body true 11) + m.deck
def Mem.boot (m : Mem) := 2^1194*m.field + body true 37

set_option maxRecDepth 24000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 3400
set_option Elab.async false

theorem fit (m : Mem) : m.deck<2^837 := by
  rcases m with ⟨_|_,_|_,_|_⟩ <;> decide +kernel

theorem launch (m : Mem) (h : m≠rest) :
    Bridge.check m.state m.delay 50 m.boot=true := by
  rcases m with ⟨_|_,_|_,_|_⟩ <;> first | exact absurd rfl h | decide +kernel

theorem silent : rest.deck=body false 24 := by decide +kernel

variable {x : Row} {j : Int} {m : Mem}

theorem finite {n t p q : Nat} {s : State}
    (h : Strip x j n q) (l : 2*t+s.width≤n) (u : Bridge.check s t p q=true) :
    Arrival x j p s t := by
  induction t generalizing x n p q with
  | zero =>
    rw [Bridge.check,decide_eq_true_eq] at u
    rw [Arrival,Ruler.origin]
    exact ⟨fun r w => by omega,h.trim (by omega) u.1,u.2⟩
  | succ t ih =>
    rw [Bridge.check,Bool.and_eq_true,decide_eq_true_eq] at u
    obtain ⟨a,b,c⟩ := ih (evolve h 1) (by omega) u.2
    rw [←Ruler.add,Nat.add_comm 1 t] at b
    refine ⟨?_,b,by omega⟩
    intro r w
    cases r with
    | zero => rw [Ruler.origin];exact ⟨q,fun i k => h i (by omega),u.1⟩
    | succ r =>
      have e := a r (by omega)
      rwa [←Ruler.add,Nat.add_comm 1 r,show p+1+r=p+(r+1) by omega] at e

theorem pulse (u : Strip x j 837 m.deck) (v : Front x j) (w : Tap.Supply x j 37)
    (d : m≠rest) : Arrival x (j-1194) 50 m.state m.delay := by
  have f : Strip x j 2031 m.field := by
    have g := Pace.join (j:=j+837) (l:=837) (by rw [show j+837-↑(837:Nat)=j by omega];exact u)
      v (fit m)
    rwa [show j+837-↑(837:Nat)=j by omega] at g
  have a : Strip x (j-1194) 3225 m.boot := Pace.join w.head f (parts true 37).1
  exact finite a (by rcases m with ⟨_|_,_|_,_|_⟩ <;> decide) (launch m d)

theorem reading (u : Strip x j 837 m.deck) : Loaded x j m := by
  intro i l
  rw [show j+345+↑i=j+↑(345+i:Nat) by omega,u _ (by omega),Mem.deck,
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),if_neg (by omega),Nat.add_sub_cancel_left]

end Rule30.HiddenFollow.Phase.Rotor

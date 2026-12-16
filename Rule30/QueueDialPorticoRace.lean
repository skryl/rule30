import Rule30.QueueDialPorticoStrip

/-! The first match is strict and entirely inside this command. Its delay reflects every symbol on the current tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n : Nat)
def delay := (meter p w).P*(K p w n-age p w n)
def turns := (1001*(body (flow p w n)+1)+1)/2

theorem positive : 0<delay p w n ∧ delay p w n<C p w n := by
  have := room p w n
  unfold delay C
  exact ⟨Nat.mul_pos (meter p w).positive (by omega),Nat.mul_lt_mul_of_pos_left
    (by omega) (meter p w).positive⟩

theorem timing :
    (meter p w).P*start p w n+delay p w n=(2*C p w n)*turns p w n := by
  have a := room p w n
  have e : start p w n=age p w n+K p w n*(1001*(body (flow p w n)+1)) := by
    rw [start,scaled,times,Nat.add_mul,Nat.one_mul,age,Bearing.openAt,K,Nat.pow_add]
    congr 1
    rw [Queue.formula,level];ac_rfl
  have u : 2*turns p w n=1001*(body (flow p w n)+1)+1 := by
    have := twice (flow p w n)
    unfold turns;omega
  rw [delay,e,←Nat.mul_add,C,Nat.mul_comm 2,Nat.mul_assoc _ 2,u,Nat.mul_assoc (meter p w).P,
    Nat.mul_add (K p w n),Nat.mul_one]
  congr 1;omega

def first (t : Nat) := matchWord p w n (rest p w n t)=true ∧
    ∀s<t,matchWord p w n (rest p w n s)=false

theorem earliest : first p w n (delay p w n) := by
  rw [first,test,timing]
  refine ⟨Nat.dvd_mul_right ..,?_⟩
  intro s l
  apply Bool.eq_false_iff.mpr
  rw [Ne,test]
  rintro ⟨k,z⟩
  have g := timing p w n
  have y := positive p w n
  have h : k<turns p w n := Nat.lt_of_mul_lt_mul_left (by omega :
      2*C p w n*k<2*C p w n*turns p w n)
  have t := Nat.mul_le_mul_left (2*C p w n) (show k+1≤turns p w n by omega)
  rw [Nat.mul_succ] at t
  omega

theorem chosen {t : Nat} (g : first p w n t) : t=delay p w n := by
  have z := earliest p w n
  rcases Nat.lt_trichotomy t (delay p w n) with a|a|a
  · exact False.elim (by have d := z.2 _ a;rw [g.1] at d;contradiction)
  · exact a
  exact False.elim (by have d := g.2 _ a;rw [z.1] at d;contradiction)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico

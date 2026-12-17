import Rule30.BobbinContactAlarm

/-! Control the wire at one instant and its future raw read follows, irrespective of every western cell. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def splice (n : Nat) (a b : Bool) (s : Nat) (y : Row) (t : Nat) :=
  if t<s then real n a b t else run y (t-s)
def Ahead (n : Nat) (a b : Bool) (s : Nat) (y : Row) :=
  ∀ i>bit n s,y i=real n a b s i

theorem unchanged (h : Ahead n a b s y) (t : Nat) (i : Int) (l : bit n t<i) :
    splice n a b s y t i=real n a b t i := by
  rw [splice]
  split
  · rfl
  rename_i g
  have e : real n a b t=run (real n a b s) (t-s) := by
    rw [real,←run_add,Nat.add_sub_of_le (by omega)]
  rw [e]
  apply light_cone
  intro j m _
  exact h j (by unfold bit at *;omega)

theorem transport (h : Ahead n a b s y) (l : s≤t) :
    splice n a b s y t (bit n t)=
      (real n a b t (bit n t) ^^ (y (bit n s) ^^ real n a b s (bit n s))) := by
  have e : real n a b t=run (real n a b s) (t-s) := by
    rw [real,←run_add,Nat.add_sub_of_le l]
  rw [splice,if_neg (by omega),e]
  by_cases q : y (bit n s)=real n a b s (bit n s)
  · rw [q,Bool.xor_self,Bool.xor_false]
    apply light_cone
    intro i p _
    by_cases u : i=bit n s
    · rw [u,q]
    exact h _ (by unfold bit at *;omega)
  have g : Rightmost y (real n a b s) (bit n s) := ⟨q,h⟩
  have r := g.after (t-s)
  rw [show bit n s+↑(t-s)=bit n t by unfold bit;omega] at r
  rw [Bool.eq_not_of_ne r.1,Bool.eq_not_of_ne q]
  simp

theorem retold (h : Ahead n a b write y) :
    splice n a b write y read (bit n read)=y (bit n write) := by
  rw [transport h (Nat.le_of_lt (timing n).2.2.1),(pair _ _ _).1,(pair _ _ _).2]
  cases y (bit n write) <;> cases a <;> cases b <;> rfl

theorem rightEdge (h : Ahead n a b s y) (v : s=write ∨ s=read) :
    let z := splice n a b s y
    (∀ t,t<arrival n → ¬alarm.fires (z t)) ∧
    z (arrival n) 0=(!y (bit n s)) ∧ z (arrival n) 1=true ∧ z (arrival n) 2=true := by
  have o : bit n (arrival n)=0 := by unfold bit;omega
  have g : s≤arrival n := by
    obtain ⟨_,_,e,f⟩ := timing n
    unfold arrival
    omega
  have p : real n a b s (bit n s)=(!(a && b)) := by
    rcases v with rfl|rfl
    · exact (pair _ _ _).1
    exact (pair _ _ _).2
  obtain ⟨e,f,u⟩ := arrived n a b
  have z := transport h g
  rw [o,e,p] at z
  refine ⟨?_,?_,(unchanged h _ _ (by rw [o];decide)).trans f,
    (unchanged h _ _ (by rw [o];decide)).trans u⟩
  · intro t l
    rw [Crossing.fires,unchanged h _ _ (by unfold bit;omega),
      unchanged h _ _ (by unfold bit;omega),unchanged h _ _ (by unfold bit;omega),
      ←Crossing.fires]
    exact prior _ _ _ l
  rw [z]
  cases y (bit n s) <;> cases a <;> cases b <;> rfl

theorem controls (h : Ahead n a b s y) (v : s=write ∨ s=read) :
    reports (splice n a b s y) (arrival n) ↔ y (bit n s)=true := by
  obtain ⟨u,e,f,g⟩ := rightEdge h v
  rw [reports,Crossing.fires,e,f,g]
  simp
  exact fun _ => u

end Rule30.ForwardLoom.Bobbin.Fifo.Contact

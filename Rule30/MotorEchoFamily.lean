import Rule30.MotorEchoMarker

/-!
One literal input selects initial count one or two. The counter then
increments 9q+2 times. Each increment adds 202 sites between its base
and the marker. In physical coordinates the earlier marker moves
82 sites east, into the initially blank half-line.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Rotor.Front (shift)
open Rotor.Front.Pair
open Signal (heard matchAt)

theorem shared (p : Program) (n q a b : Nat) (ha : target q≤Compass.count p a n)
    (hb : target q≤Compass.count p b n) (i : Int) (lt : i<address n q) :
    lastRow p n 1 (wait q) a i=lastRow p n 1 (wait q) b i := by
  by_cases low : i≤port n (wait q)
  · rw [restored p n 1 (wait q) a (by decide) _ low,
      restored p n 1 (wait q) b (by decide) _ low]
  have cell (c : Nat) (hc : target q≤Compass.count p c n) :
      lastRow p n 1 (wait q) c i=Compass.stock 0 (i-(port n (wait q)+1)) := by
    have h := below_pin (at_read p n c q) (by unfold target at hc;omega)
      (i-(port n (wait q)+1)) (by omega) (by unfold address pin at lt; unfold pin;omega)
    rwa [shift,Int.sub_add_cancel] at h
  exact (cell a ha).trans (cell b hb).symm

namespace Grow

def commands : Program := fun _ => false
def value (b : Bool) : Nat := if b then 2 else 1
def rounds (q : Nat) := 9*q+2
def launch (q : Nat) (b : Bool) := seed commands (rounds q) 1 (wait q) (value b)
def patch (q : Nat) (b : Bool) := encode commands (rounds q) 1 (wait q) (value b)
def input (q : Nat) := start (rounds q) 1 (wait q)+200
def read (q : Nat) := address (rounds q) q
def writeTime (q : Nat) := 820*rounds q
def delivery (q : Nat) := writeTime q+wait q+1

variable (q : Nat) (b : Bool)

theorem initial : machine.row (patch q b)=launch q b :=
  encoded _ _ _ _ _

theorem one_cell :
    launch q false (input q)=false ∧ launch q true (input q)=true ∧
    ∀ i : Int, i≠input q → launch q false i=launch q true i := by
  have high : ray (rounds q) (wait q)<input q := by unfold input start;omega
  have h := source.input commands
  have cell (b : Bool) : launch q b (input q)=source commands (value b) 200 := by
    rw [launch,seed,if_neg (by omega),above,shift,
      show input q+ -start (rounds q) 1 (wait q)=200 by unfold input;omega]
  refine ⟨(cell false).trans h.1,(cell true).trans h.2.1,?_⟩
  intro i hi
  unfold launch seed
  split
  · rfl
  exact h.2.2 _ (by unfold input at hi;omega)

theorem growth (k : Nat) : Compass.count commands (value b) k=value b+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Compass.count,ih,Compass.update]
    have pos : value b+k≠0 := by unfold value;split <;> omega
    simp [commands,pos,Nat.add_assoc]

theorem ready : target q≤Compass.count commands (value b) (rounds q) := by
  rw [growth]
  unfold value target rounds
  split <;> omega

theorem slot : read q=input q+82*↑(rounds q) := by
  unfold read address port pin target input start rounds
  omega

theorem stored (k : Nat) (le : k≤rounds q) :
    run (launch q b) (820*k) (input q+82*↑k)=b := by
  have h := physical commands (rounds q) 1 (wait q) (value b) (by decide) le
  rw [growth] at h
  have m := pin_value (m:=1+k) h (by omega) (by unfold value;split <;> omega)
  rw [shift,show pin (1+k)+stage (rounds q) 1 (wait q) k=input q+82*↑k by
    unfold pin stage input Compass.base;omega] at m
  have e : decide (1+k<value b+k)=b := by
    cases b
    · exact decide_eq_false (by simp [value])
    exact decide_eq_true (by simp [value])
  exact m.trans e

theorem first_difference :
    (∀ i<read q, run (launch q false) (writeTime q) i=run (launch q true) (writeTime q) i) ∧
    run (launch q false) (writeTime q) (read q)=false ∧
    run (launch q true) (writeTime q) (read q)=true := by
  refine ⟨shared commands _ q _ _ (ready q false) (ready q true),?_⟩
  rw [slot]
  exact ⟨stored _ _ _ (Nat.le_refl _),stored _ _ _ (Nat.le_refl _)⟩

theorem blank (i : Int) (hi : input q+230≤i) : launch q b i=false := by
  unfold input at hi
  rw [launch,seed,if_neg (by unfold start at hi;omega),above,shift]
  apply source.right
  have u : Compass.gap (extent (value b))=399 := by cases b <;> decide
  omega

theorem alarm : heard (launch q b) ↔ b=false := by
  rw [launch,answer _ _ _ q (ready q b),growth]
  unfold target rounds value
  cases b <;> simp <;> omega

theorem early (u : Nat) (lt : u<delivery q) : ¬matchAt (launch q b) u :=
  Counter.quiet commands _ _ _ _ _ (by unfold delivery writeTime at lt;omega)

end Grow
end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter

import Rule30.TrackChimeFrostFlightRange

/-! The binary input is just a finite piece of a single ordinary
orbit, translated to start its first flight at time zero. No
exponent or rule is embedded in the launch geometry. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line table takeOne)

def age (w : Word) := 1+Snap.pack w
def seed (w : Word) := Ruler.frame spark (age w)

theorem westEdge (w : Word) : Center.Edge (seed w) (15-2*↑(age w)) := by
  have a := edgeSpark.after (age w)
  constructor
  · rw [seed,Ruler.frame,show 15-2*(age w:Int)+↑(age w)=15-↑(age w) by omega,a.1]
  intro i g
  exact a.2 _ (by omega)

theorem eastEdge (w : Word) : seed w 15=true ∧ ∀i,15<i → seed w i=false := by
  have h := anchor (age w)
  exact ⟨(h 15 (by omega)).trans edgeSpark.1,
    fun i l => (h _ (by omega)).trans (decide_eq_false (by omega))⟩

theorem allLaunch (w : Word) (n : Nat) : left (seed w) n 0=true := by
  rw [seed,shiftLeft,born]

theorem uniquePack (u v : Word) (h : Snap.pack u=Snap.pack v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [Snap.pack,Snap.letter] at h <;> omega
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [Snap.pack,Snap.letter] at h <;> omega
    | cons b v =>
      rw [Snap.pack,Snap.pack] at h
      have e : a=b := by cases a <;> cases b <;> simp [Snap.letter] at h ⊢ <;> omega
      rw [e] at h
      rw [e,ih v (by omega)]

theorem distinct (u v : Word) (h : seed u=seed v) : u=v := by
  have a := westEdge u
  have b := westEdge v
  rw [h] at a
  apply uniquePack
  by_cases l : 15-2*(age u:Int)<15-2*(age v:Int)
  · have := b.2 _ l;rw [a.1] at this;contradiction
  by_cases g : 15-2*(age v:Int)<15-2*(age u:Int)
  · have := a.2 _ g;rw [b.1] at this;contradiction
  unfold age at *
  omega

def unitAt (i : Nat) := 2^(3*i)

theorem stretched (i : Nat) : unitAt (i+1)=8*unitAt i := by
  rw [unitAt,unitAt,show 3*(i+1)=3+3*i by omega,Nat.pow_add]

variable (p : CTS.Program) (w : Word)

def date (i : Nat) := Snap.beginTime (unitAt i) (line p w i)
def spacing (i : Nat) := Drum.tail (unitAt i) (line p w i)
def due (i k : Nat) := date p w i+k*spacing p w i
def tick (i k : Nat) := due p w i k-age w
def site (i : Nat) := depth (order p w i)

theorem zero : date p w 0=age w := by simp [date,Snap.beginTime,unitAt,age,show line p w 0=w from rfl]

theorem step (i : Nat) (h : line p w i≠[]) :
    date p w (i+1)=date p w i+Snap.pack (send p w i)*spacing p w i+2^order p w i := by
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [date,date,HiddenTile.Ivy.Fifo.tick,e,stretched,Snap.oneStep,spacing,e,
    order,e,Nat.pow_add,send,e]
  cases b <;> rfl

theorem later (i : Nat) : date p w i<date p w (i+1) := by
  by_cases h : line p w i=[]
  · rw [date,date,HiddenTile.Ivy.Fifo.tick,h,stretched]
    have l : 0<unitAt i := Nat.two_pow_pos _
    simp [takeOne,Snap.beginTime,Snap.pack]
    omega
  rw [step _ _ _ h]
  have := Nat.two_pow_pos (order p w i)
  omega

theorem restoredAge (i k : Nat) : age w+tick p w i k=due p w i k := by
  have g : age w≤date p w i := by
    induction i with
    | zero => rw [zero];exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (Nat.le_of_lt (later p w i))
  unfold tick due
  omega

theorem immediate : tick p w 0 0=0 := by simp [tick,due,zero]

theorem factor (i k : Nat) (h : line p w i=[] → k%2=0) :
    ∃a,due p w i k=2^order p w i*a ∧ a%2=1 := by
  obtain ⟨a,e,v⟩ := Snap.digit (line p w i) k h
  refine ⟨a,?_,v⟩
  rw [due,date,Snap.beginTime,spacing,Drum.tail,←Nat.mul_assoc k,←Nat.add_mul,e,
    order,Nat.pow_add,unitAt,Nat.mul_comm (2^(3*i)),Nat.mul_right_comm]

end Rule30.TrackChime.Frost.Flight

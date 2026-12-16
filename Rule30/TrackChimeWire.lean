import Rule30.TrackChimeMeter
import Rule30.TrackChimeTerminal

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

/-- An arrival at a designated read is still an external event. -/
def arrival (P w : Word) (d i : Nat) := d+strobes (table P) (init w) i
def pulses (P w : Word) (d t : Nat) :=
  ∃i,samples P w i=true ∧ arrival P w d i=t

def adjacent (u : Nat → Prop) (a b : Nat) :=
  u a ∧ a<b ∧ u b ∧ ∀t, a<t → t<b → ¬u t

def fourPulses (u : Nat → Prop) (a b c d : Nat) :=
  adjacent u a b ∧ adjacent u b c ∧ adjacent u c d

def rhythm (a b c d : Nat) :=
  ((b-a)%35=32 ∨ (b-a)%35=17) ∧ (c-b)%35=3 ∧ (d-c)%35=32

def alarm (u : Nat → Prop) :=
  ∃a b c d,fourPulses u a b c d ∧ rhythm a b c d

def lock (a b c d : Nat) :=
  (a%35=26 ∨ a%35=6) ∧ b%35=23 ∧ c%35=26 ∧ d%35=23

def locked (u : Nat → Prop) := ∃a b c d,fourPulses u a b c d ∧ lock a b c d

theorem hears (u : Nat → Prop) (a : locked u) : alarm u := by
  obtain ⟨i,j,k,l,x,b⟩ := a
  refine ⟨i,j,k,l,x,?_⟩
  have := x.1.2.1
  have := x.2.1.2.1
  have := x.2.2.2.1
  unfold lock at b
  unfold rhythm
  omega

theorem growing (P w : Word) (d : Nat) (a : i<j) :
    arrival P w d i<arrival P w d j := by
  rw [arrival,arrival,physical,physical]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (increasing P w a)
    ((panel (table P)).e.positive _)) _

theorem reflects (a : arrival P w d i<arrival P w d j) : i<j := by
  rcases Nat.lt_trichotomy i j with t|rfl|t
  · exact t
  · omega
  have := growing P w d t
  omega

theorem images (P w : Word) (d i j : Nat) :
    adjacent (pulses P w d) (arrival P w d i) (arrival P w d j) ↔ next (samples P w) i j := by
  have unique (m : Nat) (b : pulses P w d (arrival P w d m)) : samples P w m=true := by
    obtain ⟨n,h,v⟩ := b
    rcases Nat.lt_trichotomy m n with t|rfl|t
    · have := growing P w d t;omega
    · exact h
    have := growing P w d t;omega
  constructor
  · rintro ⟨h,q,g,r⟩
    refine ⟨unique _ h,reflects q,unique _ g,?_⟩
    intro k a b
    cases e : samples P w k with
    | false => rfl
    | true => exact False.elim (r _ (growing P w d a) (growing P w d b) ⟨k,e,rfl⟩)
  rintro ⟨h,q,g,r⟩
  refine ⟨⟨i,h,rfl⟩,growing P w d q,⟨j,g,rfl⟩,?_⟩
  rintro t a b ⟨k,e,rfl⟩
  have := r k (reflects a) (reflects b)
  rw [this] at e
  contradiction

theorem mapped (P w : Word) (d i j k l : Nat) :
    fourPulses (pulses P w d) (arrival P w d i) (arrival P w d j)
      (arrival P w d k) (arrival P w d l) ↔ Order.series P w i j k l := by
  rw [fourPulses,Order.series,images,images,images]

theorem distance (hP : 0<P.length) (w : Word) (d i j : Nat) :
    (arrival P w d j-arrival P w d i)%35=
      11*(moment P w j-moment P w i)%35 := by
  rw [arrival,arrival,Nat.add_sub_add_left,physical,physical,←Nat.mul_sub,
      TrackChime.scaled _ hP]

theorem check (hP : 0<P.length) (w : Word) (d i j k l : Nat) :
    rhythm (arrival P w d i) (arrival P w d j) (arrival P w d k) (arrival P w d l) ↔
      Order.pattern (moment P w i) (moment P w j) (moment P w k) (moment P w l) := by
  simp only [rhythm,distance hP,Order.pattern,startGap]
  omega

end Rule30.TrackChime

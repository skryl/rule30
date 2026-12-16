import Rule30.FlareTrackBeatCounter

/-! A one-bit timing encoder on the compressed phase stream. It never tests a gap for halting. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

/-- One alternating bit selects a five- or eleven-tick delay for
a low phase. A high resets the bit and sends the same packet. -/
def gap (h b : Nat) := if b=h%2 then 5 else 11

def fee (h : Nat) := 11-(5*(h/2+2))%11

def pace (h : Nat) (q : Nat × Nat) (b : Bool) : Nat × Nat :=
  if b then (q.1+fee h,0) else (q.1+gap h q.2,(q.2+1)%2)

/-- Elapsed time and alternating bit, omitting the virtual high. -/
def clock (h : Nat) (P u : Word) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 => pace h (clock h P u i) (signal P u (i+1))

def marks (h : Nat) (P u : Word) (t : Nat) :=
  ∃i,0<i ∧ signal P u i=true ∧ t=4+(clock h P u i).1

def stretch (h j : Nat) := 5*((j+1-h%2)/2)+11*((j+h%2)/2)

def spanTime (h k : Nat) := stretch h (k+1)+fee h

theorem addLow (h j : Nat) :
    stretch h (j+1)=stretch h j+gap h (j%2) := by
  unfold stretch gap
  split <;> omega

theorem charge (h : Nat) :
    (4+spanTime h h)%11=10 ∧ (4+spanTime h (h+2))%11=4 ∧
    (4+spanTime h (h+3))%11=4 := by
  unfold spanTime stretch fee
  omega

theorem positive (h : Nat) (P u : Word) (i : Nat) :
    (clock h P u i).1 < (clock h P u (i+1)).1 := by
  rw [clock,pace]
  unfold fee gap
  split
  · dsimp;omega
  split <;> dsimp <;> omega

theorem alternating (h : Nat) (P u : Word) (i : Nat) :
    (clock h P u i).2<2 := by
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i =>
    rw [clock,pace]
    split <;> dsimp <;> omega

theorem preClock (h : Nat) (P : Word) (l : u.length%2^(k+2)=2^k)
    (b : i≤k+1) : clock h P u i=(stretch h i,i%2) := by
  induction i with
  | zero => rw [clock];unfold stretch;congr 1;omega
  | succ j ih =>
    rw [clock,low P l (by omega) (by omega),pace,if_neg (by decide),
      ih (by omega),addLow]
    congr 1
    omega

theorem firstClock (h : Nat) (P : Word) (l : u.length%2^(k+2)=2^k) :
    clock h P u (k+2)=(spanTime h k,0) := by
  rw [clock,high P l,pace,if_pos rfl,preClock _ P l (by omega)]
  rfl

theorem shiftClock (h : Nat) (P : Word) (l : u.length%2^(k+2)=2^k) (i : Nat) :
    clock h P u (k+2+i)=
      (spanTime h k+(clock h P (Select P u k) i).1,(clock h P (Select P u k) i).2) := by
  induction i with
  | zero => rw [Nat.add_zero,firstClock _ P l,clock];rfl
  | succ i ih =>
    rw [←Nat.add_assoc,clock,ih,Nat.add_assoc,delay _ l,clock]
    simp only [pace]
    split <;> rw [Nat.add_assoc]

def trips (h : Nat) (P u : Word) := ∃t,marks h P u t ∧ t%11=10

theorem stopClock (P : Word) (l : u.length%2^(h+2)=2^h) : trips h P u := by
  refine ⟨4+spanTime h h,⟨h+2,by omega,high P l,?_⟩,(charge h).1⟩
  rw [firstClock _ P l]


theorem liveFewer (P : Word) (l : u.length%2^(k+2)=2^k)
    (f : k=h+2 ∨ k=h+3) (m : marks h P u t) (b : t%11=10) :
    ∃ t',t'<t ∧ marks h P (Select P u k) t' ∧ t'%11=10 := by
  have q : (4+spanTime h k)%11=4 := by
    rcases f with rfl|rfl
    · exact (charge h).2.1
    exact (charge h).2.2
  obtain ⟨i,g,e,rfl⟩ := m
  have a : k+2<i := by
    rcases Nat.lt_trichotomy i (k+2) with v|v|v
    · exact False.elim (Bool.false_ne_true ((low P l g v).symm.trans e))
    · rw [v,firstClock _ P l] at b
      dsimp at b
      omega
    exact v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  rw [delay P l] at e
  rw [shiftClock _ P l] at b ⊢
  dsimp at b ⊢
  have z : 0<spanTime h k := by unfold spanTime fee;omega
  exact ⟨4+(clock h P (Select P u k) j).1,by omega,⟨j,by omega,e,rfl⟩,by omega⟩

theorem liveClock (P : Word) (l : u.length%2^(k+2)=2^k)
    (f : k=h+2 ∨ k=h+3) :
    trips h P u ↔ trips h P (Select P u k) := by
  constructor
  · rintro ⟨t,m,b⟩
    obtain ⟨t',_,w,v⟩ := liveFewer P l f m b
    exact ⟨t',w,v⟩
  have q : (4+spanTime h k)%11=4 := by
    rcases f with rfl|rfl
    · exact (charge h).2.1
    exact (charge h).2.2
  rintro ⟨t,⟨j,g,e,rfl⟩,b⟩
  refine ⟨_,⟨k+2+j,by omega,by rw [delay P l];exact e,rfl⟩,?_⟩
  rw [shiftClock _ P l]
  dsimp
  omega

end Rule30.DoubleRelay.Bobbin.Track.Beat

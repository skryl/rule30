import Rule30.TrackChimeFabricQuiet

/-! Pick octal digits so that either head is exactly one active
contact before the next alignment. An empty head is recognized at
the third possible residue. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line cursor takeOne)
set_option Elab.async false
set_option maxHeartbeats 300000

def letter (b : Bool) : Nat := if b then 3 else 5
def pack : Word → Nat
  | [] => 0
  | b::v => letter b+8*pack v

def depth : Option Bool → Nat
  | none => 0
  | some true => 2
  | some false => 1

theorem within (w : Word) : pack w<8^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [pack,List.length_cons,Nat.pow_succ']
    cases b <;> simp [letter] <;> omega

theorem combine (u v : Word) : pack (u++v)=pack u+8^u.length*pack v := by
  induction u with
  | nil => simp [pack]
  | cons b u ih =>
    rw [List.cons_append,pack,pack,ih,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def beginTime (q : Nat) (w : Word) := (1+pack w)*q

theorem oneStep (q : Nat) (a w : Word) (b : Bool) :
    beginTime (8*q) (takeOne a (b::w))=
      beginTime q (b::w)+pack (if b then a else [])*Drum.tail q (b::w)+
      q*2^depth (some b) := by
  have t : takeOne a (b::w)=w++(if b then a else []) := by
    cases b <;> simp [takeOne]
  rw [t,beginTime,beginTime,combine,pack,Drum.tail,List.length_cons,Nat.pow_succ]
  have h (d m n : Nat) : d*(m*8*n)=(m*d)*(8*n) := by
    rw [Nat.mul_assoc m,Nat.mul_left_comm d m,Nat.mul_assoc m]
  rw [h]
  simp only [Nat.add_mul]
  rw [Nat.mul_left_comm (pack w) 8,←Nat.mul_assoc 8]
  cases b <;> simp [letter,depth] <;> omega

theorem reaches (q : Nat) (u : Word) (b : Bool) :
    q*2^depth (some b) ∣ Drum.tail q (b::u) := by
  rw [Drum.tail,List.length_cons,Nat.pow_succ',Nat.mul_comm _ q,←Nat.mul_assoc]
  have k : 2^depth (some b) ∣ 8 := by cases b <;> decide
  exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ k) _

theorem digit (u : Word) (k : Nat) (h : u=[] → k%2=0) :
    ∃a,1+pack u+k*8^u.length=2^depth u.head?*a ∧ a%2=1 := by
  cases u with
  | nil =>
    have := h rfl
    exact ⟨1+k,by simp [pack,depth],by omega⟩
  | cons b u =>
    rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,pack]
    cases b
    · refine ⟨3+4*pack u+4*(k*8^u.length),?_,by omega⟩
      simp [letter,depth];omega
    refine ⟨1+2*pack u+2*(k*8^u.length),?_,by omega⟩
    simp [letter,depth];omega

variable (p : CTS.Program) (w : Word) (i : Nat)

def date := beginTime (Cone.half p w i) (line p w i)
def rank := Sieve.base p w i+depth (line p w i).head?
def seat := (Sieve.field p w).distance (rank p w i)
def Good (f : Divider.Wire) := Divider.Train f (date p w i) (Divider.span p w i)

theorem frequency (n : Nat) :
    Sieve.stream p w (seat p w i) n=true ↔ 2^rank p w i ∣ n :=
  Sieve.launches (Sieve.unit p w)

theorem factor (k : Nat) (h : line p w i=[] → k%2=0) :
    ∃a,date p w i+k*Divider.span p w i=2^rank p w i*a ∧ a%2=1 := by
  obtain ⟨a,r,v⟩ := digit (line p w i) k h
  refine ⟨a,?_,v⟩
  rw [date,beginTime,Divider.span,Drum.tail,←Nat.mul_assoc k,←Nat.add_mul,r,
    Sieve.scale,rank,Nat.pow_add,Nat.mul_comm _ (2^Sieve.base p w i),Nat.mul_assoc]

theorem increasing : seat p w i<seat p w (i+1) := by
  apply Sieve.strict
  have f (b : Option Bool) : depth b≤2 := by
    cases b with
    | none => decide
    | some v => cases v <;> decide
  have := f (line p w i).head?
  unfold rank Sieve.base
  omega

end Rule30.TrackChime.Snap

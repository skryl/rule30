import Rule30.DoubleRelayBadgeRestart

/-! An ordinary program with three distinct finite lifetimes and one
productive cycle on its four two-digit inputs. In phase two a
three-letter queue can coexist with a two-letter and a one-letter queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

namespace Cycle

def tag : CTS.Program := ⟨3,by decide,fun i => [[false],[true,false],[true]][i.val]!⟩

def word (p : Nat) (q : State) : Word :=
  if p=0 then [[],[false,true],[true,true],[true,false],[false,false]][q.val]!
  else if p=1 then [[],[true],[true,false],[false,false],[false]][q.val]!
  else [[],[true,false],[false,true,false],[false],[false]][q.val]!

def move (p : Nat) (q : State) : State :=
  if p=0 then q else if p=1 then [0,1,2,3,0][q.val]! else [0,1,3,0,0][q.val]!

private theorem checked (p : Fin 3) (q : State) :
    (word p.val q=[] ↔ q=0) ∧
    Serial.pop (tag.rules p) (word p.val q)=word ((p.val+1)%3) (move p.val q) :=
  by decide +revert +kernel

def book : Book tag where
  word i := word (i%3)
  move i := move (i%3)
  empty i q := (checked ⟨i%3,by omega⟩ q).1
  pop i q := by
    have h := (checked ⟨i%3,by omega⟩ q).2
    dsimp only at h
    rw [Nat.mod_add_mod] at h
    exact h

theorem period : book.Periodic 0 3 := by
  refine ⟨by decide,?_⟩
  intro i _
  simp [book]

theorem sync (k : Nat) : Same book.program (3*k) := by
  intro i
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show 3*k+3+i=3*k+i+3 by omega,(book.repeats period).2 _ (by omega),ih]

def parse : Word → State
  | [a,b] => Admission.pack (a,b)
  | _ => 0

def encoder := book.encoder 0 3 parse

theorem encoded (x : State) : encoder.row (word 0 x)=book.input x := by
  have a : parse (book.word 0 x)=x := by decide +revert +kernel
  exact book.compiled period parse _ a

def duration (q : State) : Nat := [0,0,6,3,2][q.val]!

def life (q : State) : Option Nat := if q=1 then none else some (duration q)

theorem live (i : Nat) : book.state 1 i=1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Book.state,ih]
    change move (i%3) 1=1
    simp [move]

private theorem finite (q : State) (j : Fin 7) :
    book.state q j.val=0 ↔ q≠1 ∧ duration q≤j.val := by
  decide +revert +kernel

theorem empty (q : State) (j : Nat) :
    book.state q j=0 ↔ ∃ n,life q=some n ∧ n≤j := by
  by_cases l : j≤6
  · rw [finite q ⟨j,by omega⟩]
    by_cases a : q=1 <;> simp [life,a]
  by_cases a : q=1
  · subst q;rw [live];simp [life]
  have e : duration q≤6 := by clear a l j;decide +revert +kernel
  have u : book.state q 6=0 := (finite q 6).mpr ⟨a,e⟩
  have w (j : Nat) : book.state q (6+j)=0 := by
    induction j with
    | zero => exact u
    | succ j ih =>
      rw [←Nat.add_assoc,Book.state,ih]
      change move _ 0=0
      simp [move]
  exact iff_of_true (by rw [←show 6+(j-6)=j by omega];exact w _) ⟨_,if_neg a,by omega⟩

theorem alarm (q : State) (t : Nat) :
    report none (book.probe q) t ↔ ∃ i n,t=Mealy.date i ∧ life q=some n ∧ n≤i := by
  have a := (book.execute q).stop t
  change report none (book.probe q) t ↔ _ at a
  rw [a]
  simp only [empty,←exists_and_left]

end Cycle

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge

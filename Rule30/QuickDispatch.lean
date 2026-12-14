import Rule30.QuickIssue
import Rule30.QuickSequence

/-!
A selected command carries the NAND operands, their parity and their
complements. Four fixed fifteen-cell words detect the command without
counting earlier transfers, instructions or ticks.
-/
namespace Rule30.Quick.Dispatch
open Return (Safe resume start)
open Pace (input firstBit secondBit)

def label (p q : Bool) := Pace.marker [p,q,true,p ^^ q,!p,!q]

def tagged (x : Nat) : Bool :=
  let y := sweep x 1
  let p := y.testBit 2
  let q := y.testBit 3
  enable x && y.testBit 4 && (y.testBit 5 == (p ^^ q)) &&
    (y.testBit 6 == !p) && (y.testBit 7 == !q)

theorem fires (p q : Bool) (u : Row) :
    (label p q).fires u ↔
      (Issue.pattern p q).fires u ∧ u 6=(p ^^ q) ∧ u 7=(!p) ∧ u 8=(!q) := by
  rw [label,Pace.prior,Issue.pattern,Pace.prior]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨⟨a,b,?_⟩,h ⟨3,by simp⟩,h ⟨4,by simp⟩,h ⟨5,by simp⟩⟩
    rintro ⟨i,l⟩
    change i<3 at l
    match i with
    | 0 => exact h ⟨0,by simp⟩
    | 1 => exact h ⟨1,by simp⟩
    | 2 => exact h ⟨2,by simp⟩
    | _+3 => omega
  rintro ⟨⟨a,b,h⟩,c,d,e⟩
  refine ⟨a,b,?_⟩
  rintro ⟨i,l⟩
  change i<6 at l
  match i with
  | 0 => exact h ⟨0,by simp⟩
  | 1 => exact h ⟨1,by simp⟩
  | 2 => exact h ⟨2,by simp⟩
  | 3 => exact c
  | 4 => exact d
  | 5 => exact e
  | _+6 => omega

variable {x : Nat}

theorem issue (r : Ready x) (t : tagged x=true) : Pace.Active x := by
  simp only [tagged,Bool.and_eq_true] at t
  exact ⟨r,t.1.1.1.1⟩

theorem recognize (r : Ready x) (p q : Bool) :
    (label p q).fires (input x) ↔ tagged x=true ∧ firstBit x=p ∧ secondBit x=q := by
  have m : Pace.clocked.fires (input x) ↔ enable x=true := by
    rw [input,Pace.timing r,and_iff_right (by decide)];rfl
  rw [fires,Issue.fires,Issue.command,m]
  constructor
  · rintro ⟨⟨⟨e,v⟩,_,u,w⟩,a,b,c⟩
    rw [input,r.partial 1 (by decide)] at v u w a b c
    refine ⟨?_,u,w⟩
    simp only [tagged,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨e,v⟩,by rw [show (sweep x 1).testBit 2=p from u,
      show (sweep x 1).testBit 3=q from w];exact a⟩,
      by rw [show (sweep x 1).testBit 2=p from u];exact b⟩,
      by rw [show (sweep x 1).testBit 3=q from w];exact c⟩
  rintro ⟨t,rfl,rfl⟩
  have h := issue r t
  have v : input x 2=false := (Pace.read h).2.1
  simp only [tagged,Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨⟨⟨⟨e,k⟩,a⟩,b⟩,c⟩ := t
  rw [input,r.partial 1 (by decide)] at v ⊢
  exact ⟨⟨⟨e,k⟩,v,rfl,rfl⟩,a,b,c⟩

def verify (p q : Bool) (x : Nat) : Nat → Bool
  | 0 => false
  | k+1 => if tagged x then (firstBit x == p) && (secondBit x == q)
           else verify p q (Return.leap x) k

theorem sound {p q : Bool} {k : Nat} (u : verify p q x k=true) :
    ∃ i, i<k ∧ tagged (word x i)=true ∧ firstBit (word x i)=p ∧
      secondBit (word x i)=q ∧ ∀ j<i, tagged (word x j)=false := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    rw [verify] at u
    by_cases h : tagged x=true
    · simp only [if_pos h,Bool.and_eq_true,beq_iff_eq] at u
      exact ⟨0,by omega,h,u.1,u.2,by simp⟩
    rw [if_neg h,Return.leap_eq] at u
    obtain ⟨i,l,a,b,c,m⟩ := ih u
    refine ⟨1+i,by omega,?_⟩
    rw [word_add]
    refine ⟨a,b,c,?_⟩
    intro j t
    cases j with
    | zero => exact Bool.eq_false_iff.mpr h
    | succ j =>
      rw [Nat.add_comm,word_add]
      exact m j (by omega)

end Rule30.Quick.Dispatch

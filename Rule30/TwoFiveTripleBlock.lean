import Rule30.TwoFiveTripleSensitive

/-!
A common block interface for starting a triple debit, accepting
a transfer amount, or continuing all three pending borrows.
-/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control
open PairLatch (value terminal exact_borrow)
open Tandem (subtract)
open Four (Amount returned)
set_option Elab.async false

inductive Kind where
  | initial | relay | high
  deriving DecidableEq, Repr

structure Flags where
  b : Bool
  c : Bool
  f : Bool
  deriving DecidableEq, Repr

namespace Flags

def requests (k : Amount) : Flags := ⟨Four.B k,Four.C k,Four.F k⟩
def decode (q : Amount) : Flags := ⟨decide (q=0),decide (q=1),decide (q=2)⟩
def valid (a : Flags) := Legal 2 a.b a.c a.f
def tag (a : Flags) := label 2 a.b a.c a.f
def state (a : Flags) := returned a.tag
def first (a : Flags) (w : List Bool) := subtract w a.b
def second (a : Flags) (w : List Bool) := subtract (a.first w) a.c
def third (a : Flags) (w : List Bool) := subtract (a.second w) a.f
def next (a : Flags) (w : List Bool) : Flags :=
  ⟨terminal w a.b,terminal (a.first w) a.c,terminal (a.second w) a.f⟩

theorem inverse (q : Amount) : (decode q).state=q := by decide +revert +kernel
theorem decoded (q : Amount) : (decode q).valid=true := by decide +revert +kernel
theorem inject (a : Flags) (e : a.valid=true) : decode a.state=a := by
  rcases a with ⟨b,c,f⟩
  decide +revert +kernel

theorem lawful (a : Flags) (w : List Bool) (e : 2≤w.length) : (a.next w).valid=true := by
  have law : ∀ (n : Nat) (b c f : Bool),
      Legal 2 (b && decide (n=0)) (c && decide (n=b.toNat))
        (f && decide (n=b.toNat+c.toNat))=true := by
    intro n b c f
    by_cases t : n<3
    · exact (by decide +kernel : ∀ (i : Stage) (b c f : Bool),
        Legal 2 (b && decide (i.val=0)) (c && decide (i.val=b.toNat))
          (f && decide (i.val=b.toNat+c.toNat))=true) ⟨n,t⟩ b c f
    have m : ∀ u : Bool, u.toNat≤1 := by decide
    have := m b
    have := m c
    rw [decide_eq_false (by omega : ¬n=0),decide_eq_false (by omega : ¬n=b.toNat),
      decide_eq_false (by omega : ¬n=b.toNat+c.toNat),Bool.and_false,Bool.and_false,Bool.and_false]
    rfl
  simp only [valid,next,first,second,exact_borrow,Tandem.zero_first _ _ (show 0<w.length by omega),
    show subtract (subtract w a.b) a.c=middle w a.b a.c from rfl,empty_middle w a.b a.c e]
  exact law _ _ _ _

theorem append (a : Flags) (u v : List Bool) :
    a.first (u++v)=a.first u++(a.next u).first v ∧
    a.second (u++v)=a.second u++(a.next u).second v ∧
    a.third (u++v)=a.third u++(a.next u).third v ∧
    a.next (u++v)=(a.next u).next v := by
  simp only [first,second,third,next,Tandem.subtract_append,Tandem.terminal_append]
  simp

theorem shortage (q : Amount) (w : List Bool) (a : 2≤w.length) :
    ((requests q).next w).state.val=3-(q.val-value w) := by
  have h := Four.exact w a q
  rw [Four.result _ a] at h
  exact h

theorem sub_zero (w : List Bool) : subtract w false=w := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [subtract,Tandem.take,ih]

theorem skip (w : List Bool) (q : Amount) :
    ((decode q).next w).state=if value w=0 then q else 3 := by
  have t : ∀ i : Amount, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases t q with rfl|rfl|rfl|rfl <;>
    by_cases e : value w=0 <;>
    simp [next,decode,first,second,exact_borrow,e,state,tag,label,returned,
      sub_zero]

end Flags

namespace Kind

def index (q : Amount) : Stage := ⟨q.val-1,by omega⟩
def charge (p : Kind) (q : Amount) : Amount :=
  if p=initial ∧ q=0 then 1 else q
def flags (p : Kind) (q : Amount) :=
  if p=high then Flags.decode q else Flags.requests (p.charge q)
def packet (p : Kind) (q : Amount) : State :=
  match p with
  | initial => start (index q)
  | relay => Four.start q
  | high => (Flags.decode q).tag

def scan (p : Kind) (w : List Bool) :=
  match p with
  | initial => serial 0 w
  | relay => Four.serial w
  | high => serial 2 w

def source (p : Kind) (x : Row) (n : Nat) :=
  match p with
  | initial => Triple.source x 0 n
  | relay => Four.source x n
  | high => Triple.source x 2 n

def first (p : Kind) (x : Row) (n : Nat) :=
  match p with
  | initial => Triple.first x 0 n
  | relay => Four.first x n
  | high => Triple.first x 2 n

def second (p : Kind) (x : Row) (n : Nat) :=
  match p with
  | initial => Triple.second x 0 n
  | relay => Four.second x n
  | high => Triple.second x 2 n

def third (p : Kind) (x : Row) (n : Nat) :=
  match p with
  | initial => Triple.third x 0 n
  | relay => Four.third x n
  | high => Triple.third x 2 n

theorem initial_flags (q : Amount) :
    initial.flags q=⟨startB (index q),startC (index q),true⟩ := by decide +revert +kernel

theorem output (p : Kind) (q : Amount) (w : List Bool) (e : 2≤w.length) :
    (p.scan w).action (p.packet q)=((p.flags q).next w).tag := by
  cases p with
  | initial =>
    rw [scan,packet,start,(result_all _ _ _ _ _ (Triple.initial _)).2,initial_flags]
    have m := (time (w.length-2)).1
    rw [show w.length-2+2=w.length by omega] at m
    rw [m];rfl
  | relay => exact Four.result _ e _
  | high =>
    have a := result_all 2 w _ _ _ (show Legal 2 (Flags.decode q).b
      (Flags.decode q).c (Flags.decode q).f=true from Flags.decoded q)
    rw [(Triple.high _).1] at a
    exact a.2

variable {p : Kind} {q : Amount} {x y : Row} {w : List Bool}

theorem words (h : (p.scan w).Live x y (p.packet q)) :
    let r := p.flags q
    p.source x w.length=w ∧
    p.first x w.length=r.first w ∧
    p.second x w.length=r.second w ∧
    p.third x w.length=r.third w := by
  cases p with
  | initial =>
    have a : Active x y 0 w (startB (index q)) (startC (index q)) true :=
      ⟨Triple.initial _,h⟩
    obtain ⟨z,b,c,d⟩ := a.words
    rw [initial_flags]
    rw [b] at c
    rw [c] at d
    exact ⟨z,b,c,d⟩
  | relay =>
    obtain ⟨z,b,c,d⟩ := Four.words (k:=q) (w:=w) h
    rw [b] at c
    rw [c] at d
    exact ⟨z,b,c,d⟩
  | high =>
    have a : Active x y 2 w (Flags.decode q).b (Flags.decode q).c (Flags.decode q).f :=
      ⟨Flags.decoded _,h⟩
    obtain ⟨z,b,c,d⟩ := a.words
    rw [b] at c
    rw [c] at d
    exact ⟨z,b,c,d⟩

end Kind
end Rule30.Two.Feedback.Five.Triple

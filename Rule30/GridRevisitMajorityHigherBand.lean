import Rule30.RingSignal
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitGateRun

/-!
A period-48 clock can drive a slower contact. These lemmas transport a terminal phase and a fresh raw edit through an open eastern edge.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher
open Field.Crystal

variable {n i k w l j t : Nat} {x : Tape} {b : Bool} {a : Trace} {s : Strip}

/-- Guaranteed high and low cells across a strip of width `l+2`. -/
def Holds (x : Tape) (n l : Nat) (s : Strip) :=
  ∀ i<l+2, fits (Range.readCell s i) (x (n+i))=true

def moves (s : Strip) : Nat → Strip
  | 0 => s
  | t+1 => Range.advance (moves s t)

theorem follows (hn : 2≤n) (h : Holds x n l s) (t : Nat) :
    Holds (steps x t) n l (moves s t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 n] at *
  change Range.Inside (steps x t) n l (moves s t)
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem start (hn : 2≤n) (h : Window x n (l+2) w.testBit) :
    Holds x n l (Range.pack w l) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 n] at *
  exact Range.inside h

def check (s : Strip) (j : Nat) (b : Bool) := if b then s.1.testBit j else s.2.testBit j

theorem report (h : Holds x n l s) (hj : j<l+2) (e : check s j b=true) :
    x (n+j)=b := by
  have z := h j hj
  cases b <;> cases g : x (n+j) <;> simp [check,fits,Range.readCell,g] at e z ⊢ <;> simp [e] at z

def insert (s : Strip) (j : Nat) (v : Bool) : Strip :=
  ((s.1 ^^^ (if s.1.testBit j=v then 0 else 2^j)),
   (s.2 ^^^ (if s.2.testBit j=v then 2^j else 0)))

theorem change (h : Holds x n l s) (j : Nat) (v : Bool) :
    Holds (RingScan.replace x (n+j) v) n l (insert s j v) := by
  intro a ha
  by_cases e : a=j
  · subst a
    simp only [insert,Range.readCell,fits,Nat.testBit_xor,RingScan.replace,if_true]
    cases v <;> cases z : s.1.testBit j <;> cases y : s.2.testBit j <;>
      simp [Nat.testBit_two_pow]
  · unfold Range.readCell insert
    by_cases f : s.1.testBit j=v <;> by_cases g : s.2.testBit j=v <;>
      simpa [Range.readCell,RingScan.replace,Nat.testBit_two_pow,e,Ne.symm e,f,g] using h a ha

/-- One carrier period consists of `k` ordinary pulses. -/
def span (k : Nat) := Twin.train pulse48.reverse [] k

def outgoing (k l w : Nat) := walk (span k) w.testBit l

def ready (k l w : Nat) := Repeat.manyBits (span k) w % 2^l=w % 2^l

def closeWord (l w j : Nat) (b : Bool) :=
  Repeat.manyBits ((front b).reverse ++ span j) w % 2^l

def time (i : Nat) (b : Bool) := 48*i+(97-b.toNat)

theorem blocks (k i : Nat) : span (k*i)=Twin.train (span k) [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (append_train _ _ _).trans (congrArg (span k ++ ·) ih)

theorem length (p : Trace) (q : Tape) (j : Nat) : (walk p q j).length=p.length := by
  have cross_length (s : Trace) (v : Bool) : (cross s v).length=s.length := by
    induction s generalizing v with
    | nil => rfl
    | cons c s ih => rw [cross,List.length_cons,List.length_cons,ih]
  induction j with
  | zero => rfl
  | succ j ih => rw [walk,cross_length,ih]

theorem transport (h : live x n (k*i+j) b) (p : Window x n l w.testBit)
    (e : ready k l w) :
    Future x (n+l) (Twin.train (outgoing k l w) [] i).reverse ∧
    Window (steps x (time (k*i+j) b)) n l (closeWord l w j b).testBit := by
  have g : Steady (span k) (outgoing k l w) w l := steady rfl e
  have L (u : Nat) : (span u).length=48*u := by rw [span,train_len];rfl
  have F : (front b).length=97-b.toNat := by cases b <;> rfl
  change Future x n ((span (k*i+j)).reverse ++ front b) at h
  have head : span (k*i+j)=span j ++ Twin.train (span k) [] i := by
    rw [←blocks,Nat.add_comm]; exact append_train _ _ _
  have full := h
  rw [Future,List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse,
    L,F,head] at full
  constructor
  · rw [head,List.reverse_append,List.append_assoc] at h
    have q := (Live.split h).1
    have t : Window (steps x (Twin.train (span k) [] i).length) n l w.testBit := by
      intro u hu
      change drop (steps x _) n u=_
      rw [Repeat.before,show trace _ _ _=_ from q,
        fillLocalMany (x:=drop x n) (y:=w.testBit) p _ u hu]
      exact g.still i u hu
    have f := g.periods t i q
    have len : (Twin.train (span k) [] i).length=(Twin.train (outgoing k l w) [] i).length := by
      rw [train_len,train_len,show (outgoing k l w).length=(span k).length from
        length _ _ _]
    rw [Future,List.length_reverse,List.reverse_reverse,←len]
    rw [At,←len] at f
    exact f
  · intro u hu
    change drop (steps x _) n u=_
    rw [Repeat.before,time,full,fillLocalMany (x:=drop x n) (y:=w.testBit) p _ u hu,
      ←List.append_assoc,fill_append,fillLocalMany (g.still i) _ u hu,Repeat.many_ok]
    simp [closeWord,Nat.testBit_mod_two_pow,hu]

end Higher

end Rule30.Grid.Revisit.Majority

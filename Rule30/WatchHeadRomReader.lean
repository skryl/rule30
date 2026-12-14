import Rule30.WatchHeadRomProgram

/-!
A program-independent reader. Its first absent column terminates
the selected instruction. Every count needed for the write has
already been selected in parallel by actual Rule 30 updates.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan.Packed (pack pack_bit)

structure Counts where
  fresh : Nat
  suffix : Nat

def table (w : Word) : Option Counts :=
  if w=[] then none else some ⟨number w 1,number w 2⟩

def End (x : Row) (n : Nat) : Prop :=
  read x (1+5*n)=false ∧ ∀ i<n,read x (1+5*i)=true

def field (x : Row) (n c : Nat) := pack (fun i => read x (1+(5*i+c))) n
def load (x : Row) (n : Nat) : Option Counts :=
  if n=0 then none else some ⟨field x n 1,field x n 2⟩

theorem lengthUnique {x : Row} {n m : Nat} (h : End x n) (g : End x m) : n=m := by
  by_cases a : n<m
  · have e := g.2 n a
    rw [h.1] at e;contradiction
  by_cases b : m<n
  · have e := h.2 m b
    rw [g.1] at e;contradiction
  omega

theorem size (r : Source) (m j : Nat) (w : Word) :
    End (state r m j w) (span (emit r j w)) := by
  have l := fits r j w
  have e (i : Nat) (a : i≤span (emit r j w)) :
      read (state r m j w) (1+5*i)=decide (i<span (emit r j w)) := by
    rw [line _ _ _ _ _ (by omega)]
    simp [coil,show (5*i)%5=0 by omega,show (5*i)/5=i by omega]
  exact ⟨(e _ (Nat.le_refl _)).trans (decide_eq_false (Nat.lt_irrefl _)),
    fun i a => (e i (Nat.le_of_lt a)).trans (decide_eq_true a)⟩

theorem tall (w : Word) : 14+32*w.length≤body w := by
  induction w with
  | nil => decide
  | cons a w ih => rw [body,List.length_cons];omega

theorem capacity (w : Word) (c : Nat) (a : 1≤c) (b : c≤2) :
    span w≤number w c ∧ number w c<2^span w := by
  have cases : c=1 ∨ c=2 := by omega
  by_cases z : w=[]
  · rcases cases with e|e <;> rw [z,e] <;> decide
  have l : 1≤w.length := by cases w with | nil => contradiction | cons _ _ => simp
  have low := tall w
  have hi (u : Bool) := (bounds (u::w)).2.2
  simp only [List.length_cons,scale,show w.length+1+1=w.length+2 by omega] at hi
  have f := hi false
  have g := f
  rw [body] at g
  rw [span,if_neg z]
  rcases cases with e|e
  · rw [e,number];omega
  · rw [e,number,body]
    rw [body] at f;omega

theorem chosen (r : Source) (m j : Nat) (w : Word) (c : Nat) (a : 1≤c) (b : c≤2) :
    field (state r m j w) (span (emit r j w)) c=number (emit r j w) c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field,pack_bit]
  by_cases z : i<span (emit r j w)
  · have := fits r j w
    rw [decide_eq_true z,Bool.true_and,line _ _ _ _ _ (by omega),coil,
      show (5*i+c)/5=i by omega,show (5*i+c)%5=c by omega]
    have p : c=1 ∨ c=2 := by omega
    rcases p with e|e <;> rw [e] <;> rfl
  rw [decide_eq_false z,Bool.false_and,Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (capacity _ _ a b).2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem command (r : Source) (m j : Nat) (w : Word) :
    load (state r m j w) (span (emit r j w))=table (emit r j w) := by
  rw [load,table]
  by_cases z : emit r j w=[]
  · rw [if_pos (show span (emit r j w)=0 by rw [z];rfl),if_pos z]
  rw [if_neg (show span (emit r j w)≠0 by rw [span,if_neg z];omega),if_neg z]
  rw [chosen _ _ _ _ 1 (by decide) (by decide),chosen _ _ _ _ 2 (by decide) (by decide)]

end Rule30.HeadRom

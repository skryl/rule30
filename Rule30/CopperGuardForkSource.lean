import Rule30.CopperGuardForkStep

/-!
Unconditional source-level theorem. One branch halts at the first
drain, the other simulates every later step of the supplied cyclic
tag program. This includes later halts and arbitrary live histories.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config halted)
open Queue.Flare.Focus.Path (state live successor)
open Siren (after)

def inner (p : Program) (w : Word) (i : Nat) := enter p w+12*i

theorem execute (p : Program) (w : Word) (i : Nat) :
    current p w true (inner p w i)=lift (state p w i) := by
  induction i with
  | zero => rw [inner,Nat.mul_zero,Nat.add_zero,startHigh];rfl
  | succ i ih =>
    rw [show inner p w (i+1)=inner p w i+12 by unfold inner;omega,
      transition,ih,stepLift,successor]

theorem done {p : Program} (s : Config p) : halted (lift s) ↔ halted s := by
  change encode s.tape=[] ↔ s.tape=[]
  rw [←List.length_eq_zero_iff,size,←List.length_eq_zero_iff]
  omega

theorem earlyEmpty {p : Program} {w : Word} {b : Bool} {i j : Nat} (e : i≤j)
    (h : halted (current p w b i)) : halted (current p w b j) := by
  rw [show j=i+(j-i) by omega,transition,Siren.freeze h]
  exact h

theorem later (p : Program) (w : Word) :
    Halts CTS.next halted (start p w true) ↔ Halts CTS.next halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,h⟩
    have a := earlyEmpty (p:=p) (w:=w) (b:=true) (i:=i) (j:=inner p w i)
      (by unfold inner;omega) h
    rw [execute,done] at a
    exact ⟨i,a⟩
  rintro ⟨i,h⟩
  refine ⟨inner p w i,?_⟩
  change halted (current p w true (inner p w i))
  rw [execute,done]
  exact h

theorem stops (p : Program) (w : Word) (b : Bool) :
    Halts CTS.next halted (start p w b) ↔
      b=false ∨ Halts CTS.next halted (CTS.initial p w) := by
  cases b
  · exact iff_of_true ⟨_,empty p w⟩ (Or.inl rfl)
  simpa using later p w

theorem survives {p : Program} (s : Config p) (i : Nat) (a : i<s.tape.length) :
    ¬halted (after s i) := by
  induction i generalizing s with
  | zero => intro h;change s.tape=[] at h;rw [h,List.length_nil] at a;omega
  | succ i ih =>
    apply ih (CTS.next s)
    cases s with
    | mk j w =>
      cases w with
      | nil => simp at a
      | cons b w =>
        change i+1<(b::w).length at a
        rw [List.length_cons] at a
        cases b <;> simp [CTS.next] <;> omega

theorem extend {p : Program} {w : Word} {b : Bool} {k d : Nat}
    (a : live (program p) (input p w b) k)
    (h : d≤(current p w b k).tape.length) :
    live (program p) (input p w b) (k+d) := by
  intro i l
  by_cases e : i<k
  · exact a i e
  change ¬halted (current p w b i)
  rw [show i=k+(i-k) by omega,transition]
  exact survives _ _ (by omega)

theorem ready (p : Program) (w : Word) (b : Bool) :
    live (program p) (input p w b) (index p w+1) := by
  intro i l h
  have a := earlyEmpty (p:=p) (w:=w) (b:=b) (i:=i) (j:=index p w) (by omega) h
  rw [generated] at a
  exact List.cons_ne_nil _ _ a

theorem through (p : Program) (w : Word) (b : Bool) :
    live (program p) (input p w b) (send p w) := by
  refine extend (fun i h => ready p w b i (by omega)) ?_
  rw [generated]
  exact Nat.le_of_eq (lengthOutput p w b).symm

theorem low (p : Program) (w : Word) :
    live (program p) (input p w false) (stop p w) := by
  refine extend (through p w false) ?_
  rw [dispatch]
  exact Nat.le_of_eq (size w).symm

theorem high (p : Program) (w : Word) (i : Nat) (h : live p w i) :
    live (program p) (input p w true) (inner p w i) := by
  induction i with
  | zero =>
    rw [inner,Nat.mul_zero,Nat.add_zero]
    refine extend (through p w true) ?_
    rw [dispatch]
    change 1≤(false::encode w).length
    simp
  | succ i ih =>
    rw [show inner p w (i+1)=inner p w i+12 by unfold inner;omega]
    refine extend (ih (fun j l => h j (by omega))) ?_
    rw [execute]
    change 12≤(encode (state p w i).tape).length
    have a : (state p w i).tape.length≠0 :=
      fun g => h i (by omega) (List.length_eq_zero_iff.mp g)
    rw [size];omega

end Rule30.Copper.GuardFork

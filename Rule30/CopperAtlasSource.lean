import Rule30.CopperAtlasStep

/-! Enter any supplied cyclic tag execution on two highs. On every other generated pair the rewritten records drain completely. The payload can itself halt on the two-high branch. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
def inner (p : Program) (w : Word) (i : Nat) := enter p w true true+24*i

theorem execute (p : Program) (w : Word) (i : Nat) :
    current p w true true (inner p w i)=lift (state p w i) := by
  induction i with
  | zero => rw [inner,Nat.mul_zero,Nat.add_zero,startHigh];rfl
  | succ i ih =>
    rw [show inner p w (i+1)=inner p w i+24 by unfold inner;omega,
      transition,ih,stepLift,successor]

theorem done {p : Program} (s : Config p) : halted (lift s) ↔ halted s := by
  change encode s.tape=[] ↔ s.tape=[]
  rw [←List.length_eq_zero_iff,size,←List.length_eq_zero_iff]
  omega

theorem earlyEmpty {p : Program} {w : Word} {a b : Bool} {i j : Nat} (e : i≤j)
    (h : halted (current p w a b i)) : halted (current p w a b j) := by
  rw [show j=i+(j-i) by omega,transition,Siren.freeze h]
  exact h

theorem later (p : Program) (w : Word) :
    Halts CTS.next halted (start p w true true) ↔ Halts CTS.next halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,h⟩
    have a := earlyEmpty (p:=p) (w:=w) (a:=true) (b:=true) (i:=i) (j:=inner p w i)
      (by unfold inner;omega) h
    rw [execute,done] at a
    exact ⟨i,a⟩
  rintro ⟨i,h⟩
  refine ⟨inner p w i,?_⟩
  change halted (current p w true true (inner p w i))
  rw [execute,done]
  exact h


theorem stops (p : Program) (w : Word) (a b : Bool) :
    Halts CTS.next halted (start p w a b) ↔
      active a b ∨ Halts CTS.next halted (CTS.initial p w) := by
  by_cases h : active a b
  · exact iff_of_true ⟨_,empty p w a b h⟩ (Or.inl h)
  obtain ⟨rfl,rfl⟩ := negative h
  rw [later,or_iff_right h]

theorem extendLive {p : Program} {w : Word} {a b : Bool} {k d : Nat}
    (e : live (program p) (input p w a b) k)
    (h : d≤(current p w a b k).tape.length) :
    live (program p) (input p w a b) (k+d) := by
  intro i l
  by_cases g : i<k
  · exact e i g
  change ¬halted (current p w a b i)
  rw [show i=k+(i-k) by omega,transition]
  exact GuardFork.survives _ _ (by omega)


theorem ready (p : Program) (w : Word) (a b : Bool) :
    live (program p) (input p w a b) (send p w+1) := by
  intro i l h
  have z := earlyEmpty (p:=p) (w:=w) (a:=a) (b:=b) (i:=i) (j:=send p w) (by omega) h
  rw [decision] at z
  exact List.cons_ne_nil _ _ z

theorem through (p : Program) (w : Word) (a b : Bool) :
    live (program p) (input p w a b) (enter p w a b) := by
  have z : live (program p) (input p w a b) (send p w+5) := by
    refine extendLive (k:=send p w) (fun i h => ready p w a b i (by omega)) ?_
    rw [decision]
    simp [cfg,choice]
  rw [enter,finish,Nat.add_assoc]
  refine extendLive z ?_
  rw [released]
  simp [cfg,secondSize,zeros]

theorem low (p : Program) (w : Word) (a b : Bool) :
    live (program p) (input p w a b) (stop p w a b) := by
  refine extendLive (through p w a b) ?_
  rw [entry]
  exact Nat.le_of_eq (size w).symm

theorem high (p : Program) (w : Word) (i : Nat) (h : live p w i) :
    live (program p) (input p w true true) (inner p w i) := by
  induction i with
  | zero =>
    rw [inner,Nat.mul_zero,Nat.add_zero]
    exact through p w true true
  | succ i ih =>
    rw [show inner p w (i+1)=inner p w i+24 by unfold inner;omega]
    refine extendLive (ih (fun j l => h j (by omega))) ?_
    rw [execute]
    change 24≤(encode (state p w i).tape).length
    have a : (state p w i).tape.length≠0 :=
      fun g => h i (by omega) (List.length_eq_zero_iff.mp g)
    rw [size];omega

end Rule30.Copper.Atlas

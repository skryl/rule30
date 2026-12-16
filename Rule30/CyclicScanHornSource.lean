import Rule30.Simulation

/-! Four appendants. The five aligned blocks are closed under four real cyclic-tag deletions, including the deletion of 0000 without replacement. Emptiness agrees even at the intermediate source steps. -/
namespace Rule30.CyclicScan.Horn
open CTS
set_option Elab.async false

inductive Symbol where | zero | left | right | hold | write
  deriving Inhabited, DecidableEq, Repr

open Symbol

def bits : Symbol → List Bool
  | zero => [false,false,false,false]
  | left => [true,false,false,false]
  | right => [false,true,false,false]
  | hold => [false,false,true,false]
  | write => [false,false,false,true]

def program : CTS.Program :=
  ⟨4,by decide,fun i => bits ([right,left,zero,hold][i.val]!)⟩

def out : Symbol → List Symbol
  | zero => []
  | left => [right]
  | right => [left]
  | hold => [zero]
  | write => [hold]

def pop : List Symbol → List Symbol
  | [] => []
  | a::v => v ++ out a
def go (v : List Symbol) : Nat → List Symbol
  | 0 => v
  | k+1 => pop (go v k)

def start (v : List Symbol) := initial program (v.flatMap bits)
def source (v : List Symbol) := iterateSource CTS.next (start v)

theorem group (v : List Symbol) : source v 4=start (pop v) := by
  cases v with
  | nil => rfl
  | cons a w =>
    cases a <;> simp [source,start,program,iterateSource,CTS.next,initial,bits,pop,out,List.append_assoc] <;> decide

theorem joinSteps (c : CTS.Config program) (m n : Nat) :
    iterateSource CTS.next c (m+n)=iterateSource CTS.next (iterateSource CTS.next c m) n := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (CTS.next c)

theorem groups (v : List Symbol) (j : Nat) : source v (4*j)=start (go v j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [source,Nat.mul_succ,joinSteps,←source,ih,←source,group,go]

theorem short (v : List Symbol) (r : Nat) (l : r<4) :
    halted (source v r) ↔ v=[] := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  cases v with
  | nil =>
    rcases h with rfl|rfl|rfl|rfl <;> exact iff_of_true rfl rfl
  | cons a w =>
    rcases h with rfl|rfl|rfl|rfl <;> cases a <;>
      simp [halted,source,start,program,iterateSource,CTS.next,initial,bits]

theorem halt (v : List Symbol) (k : Nat) : halted (source v k) ↔ go v (k/4)=[] := by
  have e : source v k=source (go v (k/4)) (k%4) := by
    have g := joinSteps (start v) (4*(k/4)) (k%4)
    rw [Nat.div_add_mod,←source,groups] at g
    exact g
  rw [e,short _ _ (by omega)]

end Rule30.CyclicScan.Horn

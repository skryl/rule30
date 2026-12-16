import Rule30.CopperGuardForkEncoding
import Rule30.CopperFlagPass

/-! A live marker, rewritten from scratch every four commands. The silent
control regenerates a different queue forever and shares the calendar. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

def relay : Word := [false,false,true]
def stay : Word := [false,false,false,false,true,false,false,false]
def other : Word := [true,false,false,true]
def program : CTS.Program :=
  ⟨12,by decide,fun i => match i.val with
    | 1 | 2 | 5 | 9 => mark
    | 3 | 7 | 11 => stay
    | 6 => relay
    | _ => []⟩

def cfg (j : Nat) (w : Word) : CTS.Config program :=
  ⟨⟨j%12,Nat.mod_lt _ (by decide)⟩,w⟩

def stem : Word :=
  [false,false,false,false,false,false,true,false,false,false,false,false]
def zeros (i : Nat) := List.replicate i false
def gap (n : Nat) := 6+12*n
def extra (n : Nat) : Word := true::(zeros (gap n)++[true])
def input (n : Nat) (b : Bool) := if b then stem++extra n else stem
def current (n : Nat) (b : Bool) := state program (input n b)
def visit (m : Nat) := 15+4*m
def dropped (n : Nat) := 3*n+1
def command (n : Nat) := 19+12*n

variable (n : Nat) (b : Bool)

theorem selected : visit (dropped n)=command n := by unfold visit dropped command;omega

theorem step (j : Nat) (a : Bool) (w : Word) :
    CTS.next (cfg j (a::w))=
      cfg (j+1) (w++if a then program.rules ⟨j%12,Nat.mod_lt _ (by decide)⟩ else []) := by
  cases a <;> simp [CTS.next,cfg,program]

theorem move (i j : Nat) :
    current n b (i+j)=iterateSource CTS.next (current n b i) j := plus ..

private theorem initExtra (w : Word) :
    state program (stem++w) 12=cfg 0 (w++relay) := by
  change iterateSource CTS.next (cfg 0 (stem++w)) 12=_
  simp only [stem,List.cons_append,List.nil_append,iterateSource,step,if_pos rfl,
    if_neg Bool.false_ne_true,List.append_nil]
  rfl

theorem stored : current n false 12=cfg 0 relay := by
  have h := initExtra []
  rw [List.append_nil,List.nil_append] at h
  exact h

theorem standby : current n true 12=cfg 0 (extra n++relay) :=
  initExtra _

theorem ready : current n false 15=cfg 3 mark := by
  rw [show 15=12+3 by decide,move,stored];rfl

theorem regenerate (k : Nat) (h : k=3 ∨ k=7 ∨ k=11) :
    iterateSource CTS.next (cfg k mark) 4=cfg (k+4) mark ∧
    (iterateSource CTS.next (cfg k mark) 2).tape=[true,false] ∧
    (iterateSource CTS.next (cfg k mark) 3).tape=false::mark := by
  rcases h with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem rotate (k : Nat) (w : Word) : cfg k w=cfg (k%12) w := by simp [cfg]

theorem phase (m : Nat) : visit m%12=3 ∨ visit m%12=7 ∨ visit m%12=11 := by
  unfold visit;omega

theorem renewed (m : Nat) : current n false (visit m)=cfg (visit m%12) mark := by
  induction m with
  | zero => exact ready n
  | succ m ih =>
    rw [show visit (m+1)=visit m+4 by unfold visit;omega,move,ih,
      (regenerate _ (phase m)).1,rotate,Nat.mod_add_mod]

theorem actual : current n false (command n)=cfg 7 mark := by
  rw [←selected,renewed,selected,show command n%12=7 by unfold command;omega]

theorem skipped (k m : Nat) (w : Word) :
    iterateSource CTS.next (cfg k (zeros m++w)) m=cfg (k+m) w := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ,List.cons_append,iterateSource,step,
      if_neg Bool.false_ne_true,List.append_nil]
    change iterateSource CTS.next (cfg (k+1) (zeros m++w)) m=_
    rw [ih,show k+1+m=k+(m+1) by omega]

theorem bypass : current n true (command n)=cfg 7 other := by
  rw [show command n=12+(1+gap n) by unfold command gap;omega,move,standby,
    extra,List.cons_append,List.append_assoc,plus]
  rw [iterateSource,iterateSource,step,if_pos rfl,
    show program.rules ⟨0%12,Nat.mod_lt _ (by decide)⟩=[] from rfl,List.append_nil]
  change iterateSource CTS.next (cfg 1 (zeros (gap n)++other)) (gap n)=_
  rw [skipped,rotate,show (1+gap n)%12=7 by unfold gap;omega]

theorem accepted : current n true (command n+4)=cfg 11 stay := by
  rw [move,bypass];rfl

theorem recurring (m : Nat) :
    current n true (command n+4+24*m)=cfg 11 stay := by
  induction m with
  | zero => exact accepted n
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,move,ih,show 24=8+8+8 by decide,plus,plus,
      show iterateSource CTS.next (cfg 11 stay) 8=cfg 7 stay from rfl,
      show iterateSource CTS.next (cfg 7 stay) 8=cfg 3 stay from rfl]
    rfl

end Rule30.Coupler.Copy

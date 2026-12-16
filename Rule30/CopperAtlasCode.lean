import Rule30.CopperAtlasArray
import Rule30.CopperGuardForkSocket

/-! A cyclic tag compiler with two independent control symbols. The first pass writes a full record bank and a guarded pair. A second pass rewrites every record before dispatch. -/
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
def span (p : Program) := 24*p.size
def symbol (b : Bool) := b::zeros 23
def encode := blocks symbol
def literal (p : Program) (b : Bool) := mark (span p) b.toNat
def first (p : Program) (b : Bool) := mark (span p) (15+b.toNat)
def second (p : Program) (b : Bool) := mark (span p) (5+b.toNat)
def left (a : Bool) : Word := [false,true,true,a]
def right (b : Bool) : Word := [b,true,true,false]
def framed (a b : Bool) := left a++right b
def tag (a b : Bool) : Word := [false,false,!a,a,false,!b,b]

def rule (p : Program) (i : Nat) : Word :=
  if i=0 then first p false else
  if i=1 then first p true else
  if i=2 then left false else
  if i=3 then left true else
  if i=5 then right false else
  if i=6 then right true else
  if i=10 then [false] else
  if i=11 then [false] else
  if i=20 then symbol false else
  if i=21 then symbol true else
  if i=22 then second p false else
  if i=23 then second p true else
  if i%24=17 then encode (p.rules ⟨i/24%p.size,Nat.mod_lt _ p.positive⟩) else []

-- The block-reading argument follows GuardFork.read and GuardFork.many,
-- now with two rewrites before the final 24-command inner machine.
theorem large (p : Program) : 24≤span p := by have := p.positive;unfold span;omega

def program (p : Program) : Program :=
  ⟨span p,by have := large p;omega,fun i => rule p i.val⟩

def cfg (p : Program) (k : Nat) (w : Word) : Config (program p) :=
  ⟨⟨k%span p,Nat.mod_lt _ (program p).positive⟩,w⟩

theorem step (p : Program) (k : Nat) (b : Bool) (v : Word) :
    CTS.next (cfg p k (b::v))=cfg p (k+1) (v++if b then rule p (k%span p) else []) := by
  cases b <;> simp [cfg,CTS.next,program]

theorem cyclic (p : Program) (k m : Nat) (w : Word) :
    cfg p (k+m*span p) w=cfg p k w := by
  simp [cfg]

theorem skip (p : Program) (k m : Nat) (v : Word) :
    after (cfg p k (zeros m++v)) m=cfg p (k+m) v := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ,List.cons_append,Nat.add_comm m 1,add]
    change after (CTS.next (cfg p k (false::(zeros m++v)))) m=_
    rw [step,if_neg Bool.false_ne_true,List.append_nil,ih,←Nat.add_assoc]

theorem read (p : Program) (k j : Nat) (h : j<span p) (v : Word) :
    after (cfg p k (mark (span p) j++v)) (span p)=
      cfg p k (v++rule p ((k+j)%span p)) := by
  let a := span p-j-1
  have z : j+(1+a)=span p := by unfold a;omega
  rw [mark,List.append_assoc,List.cons_append]
  conv => lhs;arg 2;rw [←z]
  rw [add,skip,add]
  change after (CTS.next (cfg p (k+j) (true::(zeros a++v)))) a=_
  rw [step,if_pos rfl,List.append_assoc,skip,
    show k+j+1+a=k+1*span p by omega,cyclic]

def cost (p : Program) (w : Word) := w.length*span p

theorem many (p : Program) (k : Nat) (f g : Bool → Word)
    (a : ∀ b v, after (cfg p k (f b++v)) (span p)=cfg p k (v++g b))
    (w v : Word) :
    after (cfg p k (blocks f w++v)) (cost p w)=cfg p k (v++blocks g w) := by
  induction w generalizing v with
  | nil => rw [blocks,blocks,List.nil_append,List.append_nil,cost,List.length_nil,Nat.zero_mul];rfl
  | cons b w ih =>
    rw [blocks,List.append_assoc,cost,List.length_cons,Nat.succ_mul,Nat.add_comm,add,a,
      List.append_assoc,←cost,ih,blocks,List.append_assoc]

theorem width (p : Program) (f : Bool → Word) (a : ∀ b,(f b).length=span p) (w : Word) :
    (blocks f w).length=cost p w := by
  induction w with
  | nil => simp [blocks,cost]
  | cons b w ih =>
    rw [blocks,List.length_append,a,ih,cost,cost,List.length_cons,Nat.succ_mul,Nat.add_comm]


theorem literalSize (p : Program) (w : Word) : (blocks (literal p) w).length=cost p w :=
  width p _ (fun b => markSize _ _ (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)) w


theorem firstSize (p : Program) (w : Word) : (blocks (first p) w).length=cost p w :=
  width p _ (fun b => markSize _ _ (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)) w

theorem secondSize (p : Program) (w : Word) : (blocks (second p) w).length=cost p w :=
  width p _ (fun b => markSize _ _ (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)) w

end Rule30.Copper.Atlas

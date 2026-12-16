import Rule30.CopperGuardBankShape

/-!
A generated flag can select immediate drainage or entry into an
arbitrary cyclic tag computation. The compiler is independent of
the flag and the supplied tape. Each simulated command uses twelve
cyclic commands after dispatch.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config)
open Siren (after add)

def blocks (f : Bool → Word) : Word → Word
  | [] => []
  | b::w => f b++blocks f w

def zeros (k : Nat) := List.replicate k false
def mark (n i : Nat) := zeros i++true::zeros (n-i-1)
def symbol (b : Bool) := b::zeros 11
def encode := blocks symbol
def span (p : Program) := 12*p.size
def record (p : Program) (b : Bool) := mark (span p) (4+b.toNat)
def literal (p : Program) (b : Bool) := mark (span p) (6+b.toNat)
def flag (b : Bool) : Word := [b,true]

def rule (p : Program) (i : Nat) : Word :=
  if i=0 then flag true else
  if i=2 then flag false else
  if i=3 then [false] else
  if i=7 then record p false else
  if i=8 then record p true else
  if i=9 then symbol false else
  if i=10 then symbol true else
  if i%12=6 then encode (p.rules ⟨i/12%p.size,Nat.mod_lt _ p.positive⟩) else []

theorem large (p : Program) : 12≤span p := by have := p.positive;unfold span;omega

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

theorem markSize (n j : Nat) (h : j<n) : (mark n j).length=n := by
  simp [mark,zeros];omega

theorem literalSize (p : Program) (w : Word) : (blocks (literal p) w).length=cost p w :=
  width p _ (fun b => markSize _ _ (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)) w

theorem recordSize (p : Program) (w : Word) : (blocks (record p) w).length=cost p w :=
  width p _ (fun b => markSize _ _ (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)) w

end Rule30.Copper.GuardFork

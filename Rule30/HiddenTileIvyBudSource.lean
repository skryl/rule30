import Rule30.HiddenTileIvyBudBreak

/-! One physical turn implements four cyclic tag steps.
Both initial symbols may write. The second generated one reaches
the productive command only if the first generated one occupied
the preceding delete command. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Fifo (Word line table takeOne)
open Willow (Slot older newer)

def source : CTS.Program where
  size := 4
  positive := by decide
  rules j := if j.val<2 then [true] else if j.val=2 then [] else [true,true]

def waiting (a b : Bool) : Word :=
  (if a then [true] else []) ++ (if b then [true] else [])
def written (b : Bool) : Word := if b then [true,true] else []
def turnWord (i : Slot) (k : Nat) :=
  if k=0 then [older i,newer i] else written (product i)
def feed (a b : Bool) := line source [a,b]

variable {a b : Bool} {k : Nat}

theorem rules (k : Nat) :
    table source (4*k)=[true] ∧ table source (4*k+1)=[true] ∧
    table source (4*k+2)=[] ∧ table source (4*k+3)=[true,true] := by
  have e : ∀u,table source u=
      if u%4<2 then [true] else if u%4=2 then [] else [true,true] := fun _ => rfl
  simp only [e]
  rw [show 4*k%4=0 by omega,show (4*k+1)%4=1 by omega,
    show (4*k+2)%4=2 by omega,show (4*k+3)%4=3 by omega]
  decide

theorem branch (u v : Bool) (h : feed a b (4*k)=[u,v]) :
    feed a b (4*k+1)=[v]++(if u then [true] else []) ∧
    feed a b (4*k+2)=waiting u v ∧
    feed a b (4*k+3)=(if u && v then [true] else []) ∧
    feed a b (4*(k+1))=written (u && v) := by
  obtain ⟨q,r,s,t⟩ := rules k
  unfold feed at h ⊢
  rw [Nat.mul_succ]
  simp only [Fifo.tick,q,r,s,t,h]
  cases u <;> cases v <;> decide

theorem lineAt (a b : Bool) (k : Nat) :
    feed a b (4*k)=turnWord (Willow.pair a b) k := by
  induction k with
  | zero => rw [turnWord,Willow.pair.left,Willow.pair.right];rfl
  | succ k ih =>
    rw [turnWord,if_neg (Nat.succ_ne_zero _),product,Willow.pair.left,Willow.pair.right]
    cases k with
    | zero =>
      rw [turnWord,if_pos rfl,Willow.pair.left,Willow.pair.right] at ih
      exact (branch a b ih).2.2.2
    | succ u =>
      rw [turnWord,if_neg (Nat.succ_ne_zero _),product,Willow.pair.left,Willow.pair.right] at ih
      cases e : a && b with
      | false =>
        rw [e] at ih
        exact Fifo.line.done (k:=4*(u+1)) ih (by omega)
      | true =>
        rw [e] at ih
        exact (branch true true ih).2.2.2

theorem halts (a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial source [a,b]) ↔ (a && b)=false := by
  constructor
  · rintro ⟨t,h⟩
    have z : feed a b (4*(t+1))=[] := Fifo.line.done (p:=source) (w:=[a,b]) (k:=t) h (by omega)
    rw [lineAt,turnWord,if_neg (Nat.succ_ne_zero _),product,Willow.pair.left,Willow.pair.right,written] at z
    split at z
    · contradiction
    simp_all
  intro h
  refine ⟨4,?_⟩
  change feed a b (4*1)=[]
  rw [lineAt,turnWord,if_neg (by decide),product,Willow.pair.left,Willow.pair.right,h]
  rfl

end Rule30.HiddenTile.Ivy.Bud

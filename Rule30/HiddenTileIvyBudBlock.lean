import Rule30.HiddenTileIvyBudSource

/-! One fixed cyclic program and initial inputs of arbitrary
length. The first two steps write zero, one or two symbols.
A pending pair reaches the productive phase only after the
intervening zeros and the first generated one are consumed. -/
namespace Rule30.HiddenTile.Ivy.Bud.Block
open Fifo (Word line config table takeOne)

def zeros (u : Nat) : Word := List.replicate u false
def word (n : Nat) (a b : Bool) := [a,b]++zeros (4*n)
def queue (n : Nat) (a b : Bool) := line source (word n a b)
def pending (u : Nat) (v : Bool) := zeros u ++ [true] ++ (if v then [true] else [])

def target : Plan.Target where
  prog := source
  mark := ⟨3,by exact (by decide : 3<4)⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val<2 then [true] else if i.val=2 then [] else [true,true]).length≤2
    split
    · decide
    split <;> decide

def marked (n : Nat) (a b : Bool) (t : Nat) :=
  target.marked (config source (word n a b) t)

variable {n k t u : Nat} {a b : Bool}

theorem marked.active (n : Nat) (a b : Bool) (t : Nat) :
    marked n a b t ↔ t%4=3 ∧ (queue n a b t).head?=some true := by
  change ((config source (word n a b) t).phase=target.mark ∧
      (queue n a b t).head?=some true) ↔ _
  by_cases e : (queue n a b t).head?=some true
  · have d : line source (word n a b) t≠[] := by
      change queue n a b t≠[]
      intro h;rw [h] at e;contradiction
    rw [Fifo.phase d,Fin.ext_iff]
    rfl
  simp [e]

theorem writtenPair (n : Nat) (a b : Bool) :
    queue n a b 2=zeros (4*n)++waiting a b := by
  rw [queue,Fifo.tick,Fifo.tick]
  change takeOne [true] (takeOne [true] ([a,b]++zeros (4*n)))=_
  cases a <;> cases b <;> simp [takeOne,waiting]

theorem strip (a b : Bool) (l : u≤4*n) :
    queue n a b (2+u)=zeros (4*n-u)++waiting a b := by
  induction u with
  | zero => exact writtenPair _ _ _
  | succ u ih =>
    unfold queue at ih ⊢
    rw [←Nat.add_assoc,Fifo.tick,ih (by omega),
      show 4*n-u=4*n-(u+1)+1 by omega,zeros,List.replicate_succ,List.cons_append]
    rfl

theorem delayed (n : Nat) (a b : Bool) (l : 2≤t) :
    queue n a b (4*n+t)=feed a b t := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  induction t with
  | zero =>
    rw [Nat.add_zero]
    rw [Nat.add_comm,strip a b (Nat.le_refl _),Nat.sub_self]
    have z : feed a b (4*0)=[a,b] := rfl
    exact (branch a b z).2.1.symm
  | succ t ih =>
    have e : table source (4*n+(2+t))=table source (2+t) := by
      apply congrArg source.rules
      apply Fin.ext
      change (4*n+(2+t))%4=(2+t)%4
      omega
    unfold queue feed at ih ⊢
    rw [show 2+(t+1)=2+t+1 by omega,←Nat.add_assoc,Fifo.tick,Fifo.tick source [a,b],ih (by omega),e]

theorem returning (n : Nat) (a b : Bool) (k : Nat) :
    queue n a b (4*n+4*(k+1))=written (a && b) := by
  rw [delayed _ _ _ (by omega),lineAt,turnWord,if_neg (Nat.succ_ne_zero _),
    product,Willow.pair.left,Willow.pair.right]

theorem arrives (n : Nat) (a b : Bool) :
    queue n a b (4*n+3)=(if a && b then [true] else []) := by
  rw [delayed _ _ _ (by decide)]
  have z : feed a b (4*0)=[a,b] := rfl
  exact (branch a b z).2.2.1

theorem halts (n : Nat) (a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial source (word n a b)) ↔ (a && b)=false := by
  constructor
  · rintro ⟨t,h⟩
    have e : queue n a b (4*n+4*(t+1))=[] :=
      Fifo.line.done (p:=source) (w:=word n a b) (k:=t) h (by omega)
    rw [returning,written] at e
    split at e
    · contradiction
    simp_all
  intro e
  refine ⟨4*n+4*(0+1),?_⟩
  change queue n a b (4*n+4*(0+1))=[]
  rw [returning,e]
  rfl

end Rule30.HiddenTile.Ivy.Bud.Block

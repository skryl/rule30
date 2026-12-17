import Rule30.BobbinTritGateRows

/-! Replace just the third active marker by a stable string of
Y blocks. Its leading position still receives a real phase-two
command on every cycle. It now reads zero independently of both
earlier operands. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Maps joined stable)
set_option Elab.async false

def front (a b : Bool) : Tape := [digit a,digit b]
def muted (a b : Bool) (v : Tape) (m n : Nat) :=
  layer (front a b) n++(copies Y m++layer v n)
def after (a b : Bool) (v : Tape) (m j : Nat) : Nat → Nat
  | 0 => j
  | n+1 => after a b v m j n+(muted a b v m n).length

variable (r : Nat) (a b : Bool) (m : Nat) (d : Digit) (w : Tape)

theorem moves (n : Nat) : Maps (muted a b w m n) (muted a b w m (n+1)) :=
  joined (transfer _ _) (joined (stable _) (transfer _ _))

theorem shorterBy (n : Nat) :
    (layer (wire a b w) n).length=(muted a b w 3 n).length+5*((n+1)/3) := by
  rw [show wire a b w=front a b++1::w from rfl,layerAppend,layerCons,muted]
  simp only [List.length_append,slotWidth,copies.length,show Y.length=5 from rfl,
    show (1 : Digit).val=1 from rfl]
  omega

theorem atStart : slot (digit a) (3*r)=cell r a a := by
  rw [slot,show clock (3*r)=0 from Fin.ext (show 3*r%3=0 by omega),checkpoints,
    show 3*r/3=r by omega]
  cases a <;> rfl

theorem atNext : slot (digit a) (3*r+1)=printed r a a++guard := by
  have h := (shift (digit a) (3*r)).2
  rw [atStart] at h
  exact h.symm.trans (unit _ _ _).2

theorem leading (u : Word) :
    (layer (front a b) (3*r)++u)[first r]?=some a ∧
    (layer (front a b) (3*r)++u)[second r]?=some b := by
  have f (p : Bool) : (cell r p p)[first r]?=some p := by
    rw [cell,first,List.getElem?_append_right (by
      rw [copies.length,show Y.length=5 from rfl];omega),copies.length,
      show Y.length=5 from rfl,Nat.add_sub_cancel_left]
    rfl
  rw [front,layerCons,layerCons,atStart,atStart,show layer [] _=[] from rfl,List.append_nil,
    List.append_assoc,List.getElem?_append_left (by rw [cellSize,first];omega),f,
    List.getElem?_append_right (by rw [cellSize,second];omega),cellSize,
    show second r-5*(r+3)=first r by unfold first second;omega,
    List.getElem?_append_left (by rw [cellSize,first];omega),f]
  exact ⟨rfl,rfl⟩

theorem detail :
    muted a b (d::w) m (3*r+1)=pair r a b a b++
      (copies Y (2+m+r)++(tail d (clock (3*r+1))++layer w (3*r+1))) := by
  have h : copies Y (2+m+r)=guard++(copies Y m++copies Y r) := by
    rw [Nat.add_assoc,blanks,blanks]
    rfl
  rw [muted,front,layerCons,layerCons,atNext,atNext,show layer [] _=[] from rfl,
    List.append_nil,layerCons,slot,show (3*r+1)/3=r by omega,pair,h]
  simp only [List.append_assoc]

theorem dark (e : 0<m) : (muted a b (d::w) m (3*r+1))[third r]?=some false := by
  have l : a.toNat+b.toNat≤r+2 := by cases a <;> cases b <;> simp <;> omega
  let k := r+2-(a.toNat+b.toNat)
  have h : copies Y (2+m+r)=copies Y k++(Y++copies Y (2+m+r-k-1)) := by
    rw [←show copies Y (2+m+r-k-1+1)=Y++copies Y (2+m+r-k-1) from rfl,←blanks,show k+(2+m+r-k-1+1)=2+m+r by unfold k;omega]
  have p : third r=(pair r a b a b).length+(copies Y k).length+3 := by
    rw [pairSize,copies.length,show Y.length=5 from rfl]
    unfold k third
    omega
  rw [detail,h,List.append_assoc (copies Y k),←List.append_assoc (pair r a b a b),p,
    List.getElem?_append_right (by rw [List.length_append];omega),
    List.length_append,Nat.add_sub_cancel_left]
  rfl

variable {x : Word} {j n : Nat} {a b d w r m}

theorem quietInputs (e : phase j=4) (q : line source x j=muted a b w m (3*r)) :
    Write x (j+first r) 2 a ∧ Write x (j+second r) 2 b := by
  have h := leading r a b (copies Y m++layer w (3*r))
  exact ⟨readAt e q h.1,readAt e q h.2⟩

theorem quietOutput (p : 0<m) (e : phase j=4) (q : line source x j=muted a b (d::w) m (3*r+1)) :
    Write x (j+third r) 2 false := readAt e q (dark _ _ _ _ _ _ p)

theorem ongoing (e : phase j=4) (q : line source x j=muted a b w m 0) (n : Nat) :
    phase (after a b w m j n)=4 ∧ line source x (after a b w m j n)=muted a b w m n := by
  induction n with
  | zero => exact ⟨e,q⟩
  | succ n ih => exact advance ih.1 ih.2 (moves _ _ _ _ _)

end Rule30.ForwardLoom.Bobbin.Trit.Gate

import Rule30.BobbinTritCausal

/-! A separate two-input NOR on the growing trajectory. The fourth
cells in the first two blocks are independently replaceable binary
operands. Each extra X moves the third packet by exactly five places. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line table)
open Fifo (phase)
open Weft (Maps joined stable)
set_option Elab.async false

def digit (a : Bool) : Digit := if a then 2 else 0
def core (a z : Bool) : Word := [false,!a,a,z,false]
def emit (a z : Bool) := (if a then Y else P)++(if z then X else [])
def cell (r : Nat) (a z : Bool) := copies Y r++(core a z++guard)
def printed (r : Nat) (a z : Bool) := copies Y r++emit a z
def pair (r : Nat) (a b z t : Bool) := (printed r a z++guard)++printed r b t
def input (r : Nat) (a b z t : Bool) (w : Tape) :=
  cell r a z++(cell r b t++((copies Y r++(P++guard))++layer w (3*r)))
def output (r : Nat) (a b z t : Bool) (w : Tape) :=
  pair r a b z t++(copies Y (r+2)++((Z++guard)++layer w (3*r+1)))

def first (r : Nat) := 5*r+3
def second (r : Nat) := 5*(2*r+3)+3
def third (r : Nat) := 5*(3*r+6)+3
def wire (a b : Bool) (w : Tape) := digit a::digit b::1::w
def nor (a b : Bool) := !(a || b)

variable (r : Nat) (a b z t : Bool) (w : Tape)

theorem directed : Maps (core a z) (emit a z) := by cases a <;> cases z <;> exact ⟨rfl,rfl⟩

theorem stableGuard : Maps guard guard := joined Weft.letters.1 Weft.letters.1

theorem unit : Maps (cell r a z) (printed r a z++guard) := by
  rw [printed,List.append_assoc]
  exact joined (stable _) (joined (directed _ _) stableGuard)

theorem gate : Maps (input r a b z t w) (output r a b z t w) := by
  have y := joined (stable r) (joined Weft.letters.2.2.1 stableGuard)
  have u := joined (unit r a z) (joined (unit r b t) (joined y (transfer w (3*r))))
  have e : copies Y (r+2)=guard++copies Y r := by rw [Nat.add_comm,blanks];rfl
  rw [output,pair,e]
  simp only [input,List.append_assoc] at u ⊢
  exact u

theorem atEntry : layer (wire a b w) (3*r)=input r a b a b w := by
  have f : clock (3*r)=0 := by apply Fin.ext;change (3*r)%3=0;omega
  have g (h : Bool) : glyph (digit h)=core h h := by cases h <;> rfl
  rw [wire,layerCons,layerCons,layerCons,input,cell,cell,slot,slot,slot,
    f,checkpoints,checkpoints,checkpoints,g,g,show glyph 1=P from rfl,
    show 3*r/3=r by omega]

theorem cellSize : (cell r a z).length=5*(r+3) := by
  rw [cell,List.length_append,copies.length,show Y.length=5 from rfl]
  change 5*r+15=_
  omega

theorem printedSize : (printed r a z).length=5*(r+1+z.toNat) := by
  cases a <;> cases z <;> simp [printed,emit,copies.length,Y,P,X] <;> omega

theorem pairSize : (pair r a b z t).length=5*(2*r+4+z.toNat+t.toNat) := by
  rw [pair,List.length_append,List.length_append,printedSize,printedSize,
    show guard.length=10 from rfl]
  omega

theorem adjust (v : Bool) : (cell r a v).set (first r) z=cell r a z := by
  rw [cell,first,List.set_append_right _ _ (by
    rw [copies.length,show Y.length=5 from rfl];omega),copies.length,
    show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  rfl

theorem change :
    ((layer (wire a b w) (3*r)).set (first r) z).set (second r) t=input r a b z t w := by
  rw [atEntry,input,List.set_append_left _ _ (by rw [cellSize,first];omega),adjust,
    List.set_append_right _ _ (by rw [cellSize,second];omega),cellSize,
    show second r-5*(r+3)=first r by unfold first second;omega,
    List.set_append_left _ _ (by rw [cellSize,first];omega),adjust]
  rfl

theorem heads : (input r a b z t w)[first r]?=some z ∧
    (input r a b z t w)[second r]?=some t := by
  have f (p q : Bool) : (cell r p q)[first r]?=some q := by
    rw [cell,first,List.getElem?_append_right (by
      rw [copies.length,show Y.length=5 from rfl];omega),copies.length,
      show Y.length=5 from rfl,Nat.add_sub_cancel_left]
    rfl
  rw [input,List.getElem?_append_left (by rw [cellSize,first];omega),f,
    List.getElem?_append_right (by rw [cellSize,second];omega),cellSize,
    show second r-5*(r+3)=first r by unfold first second;omega,
    List.getElem?_append_left (by rw [cellSize,first];omega),f]
  exact ⟨rfl,rfl⟩

theorem result : (output r a b z t w)[third r]?=some (nor z t) := by
  have l : z.toNat+t.toNat≤r+2 := by cases z <;> cases t <;> simp <;> omega
  let k := r+2-(z.toNat+t.toNat)
  have e : copies Y (r+2)=copies Y k++copies Y (z.toNat+t.toNat) := by
    rw [←blanks,Nat.sub_add_cancel l]
  have p : third r=(pair r a b z t).length+(copies Y k).length+3 := by
    rw [pairSize,copies.length,show Y.length=5 from rfl]
    unfold k third
    omega
  rw [output,e,List.append_assoc (copies Y k),←List.append_assoc (pair r a b z t),p,List.getElem?_append_right (by
      rw [List.length_append];omega),List.length_append,Nat.add_sub_cancel_left]
  cases z <;> cases t <;> rfl

end Rule30.ForwardLoom.Bobbin.Trit.Gate

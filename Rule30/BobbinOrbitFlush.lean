import Rule30.ForwardLoomBobbinFifo

/-!
The same five binary appendants throughout. Reading the final high
of 01001 at phase 3 inserts a singleton. Six sweeps then drain the
whole prefix, of any length.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open Fifo (Digit phase scan children)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def H : Word := [false,true,false,false,true]
def bank (r : Nat) (u : Word) := copies Y r++u
def seed (r : Nat) (b : Bool) := zeros 4++bank r (if b then H else X)
def stride (r : Nat) := 5*(r+1)
def cost (r : Nat) := 26*(r+1)+2

def At (x : Word) (t : Nat) (p : Digit) (w : Word) :=
  phase t=p ∧ line source x t=w
def Sends (p q : Digit) (w z : Word) :=
  (scan p w).write=q ∧ children (scan p w).ones=z

variable {p q a : Digit} {x w z v y : Word} {t : Nat}
variable (r : Nat)

theorem Sends.join (u : Sends p q w z) (h : Sends q a v y) :
    Sends p a (w++v) (z++y) := by
  rw [Sends,scan.append,u.1]
  refine ⟨h.1,?_⟩
  change children ((scan p w).ones++(scan q v).ones)=_
  rw [children,List.flatMap_append,←children,←children,u.2,h.2]

theorem Sends.copies (u : Sends p p w z) (k : Nat) :
    Sends p p (Bobbin.copies w k) (Bobbin.copies z k) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact u.join ih

theorem At.pass (h : At x t p w) (u : Sends p q w z) :
    At x (t+w.length) q z := by
  have a := scan.write t w
  have b := Fifo.produced x t
  rw [Fifo.read,h.2,h.1,u.2] at b
  rw [h.1,u.1] at a
  exact ⟨a.symm,b⟩

theorem start (b : Bool) : At (seed r b) 4 4 (bank r (if b then H else X)) := by
  refine ⟨rfl,?_⟩
  rw [show 4=0+(zeros 4).length by rfl,Fifo.sweep (x:=zeros 4)
    (y:=bank r (if b then H else X)) (by rfl)]
  change _++[]=_
  exact List.append_nil _

theorem count (l : w.length=5) : (bank r w).length=stride r := by
  rw [bank,List.length_append,copies.length,l,show Y.length=5 by rfl,stride]
  omega

theorem steady : Sends 4 4 (copies Y r) (copies Y r) :=
  (show Sends 4 4 Y Y from ⟨rfl,rfl⟩).copies _

theorem clear (h : At x t 4 (bank r H)) :
    At x (t+stride r) 4 (bank r (P++[false])) ∧
    At x (t+2*stride r+1) 0 (bank r Z) ∧
    At x (t+3*stride r+1) 0 (copies X (r+1)++[false]) ∧
    At x (t+4*stride r+2) 1 (copies Y (r+1)) ∧
    At x (t+5*stride r+2) 1 (zeros (r+1)) := by
  have a := h.pass ((steady r).join (show Sends 4 4 H (P++[false]) from ⟨rfl,rfl⟩))
  rw [count r (w:=H) rfl] at a
  have b := a.pass ((steady r).join (show Sends 4 0 (P++[false]) Z from ⟨rfl,rfl⟩))
  rw [show t+stride r+(copies Y r++(P++[false])).length=t+2*stride r+1 by
    simp [stride,copies.length,P,Y];omega] at b
  have c := b.pass (((show Sends 0 0 Y X from ⟨rfl,rfl⟩).copies r).join
    (show Sends 0 0 Z (X++[false]) from ⟨rfl,rfl⟩))
  rw [show t+2*stride r+1+(copies Y r++Z).length=t+3*stride r+1 by
    simp [stride,copies.length,Y,Z];omega,←List.append_assoc,←copies.back] at c
  have d := c.pass (((show Sends 0 0 X Y from ⟨rfl,rfl⟩).copies (r+1)).join
    (show Sends 0 1 [false] [] from ⟨rfl,rfl⟩))
  rw [show t+3*stride r+1+(copies X (r+1)++[false]).length=t+4*stride r+2 by
    rw [List.length_append,copies.length,show X.length=5 by rfl,List.length_singleton]
    unfold stride;omega,List.append_nil] at d
  have e := d.pass ((show Sends 1 1 Y [false] from ⟨rfl,rfl⟩).copies (r+1))
  rw [show t+4*stride r+2+(copies Y (r+1)).length=t+5*stride r+2 by
    rw [copies.length,show Y.length=5 by rfl];unfold stride;omega] at e
  exact ⟨a,b,c,d,e⟩

theorem lows (h : line source x t=zeros r) (k : Nat) (le : k≤r) :
    line source x (t+k)=zeros (r-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [←Nat.add_assoc,tick,ih (by omega),show r-k=r-(k+1)+1 by omega]
    rfl

theorem exhausts (h : At x t 4 (bank r H)) (k : Nat) :
    line source x k=[] ↔ t+cost r≤k := by
  have z := (clear r h).2.2.2.2.2
  have g := lows _ z (r+1) (by omega)
  have a := lows _ z r (by omega)
  have e : t+5*stride r+2+r+1=t+cost r := by unfold stride cost;omega
  constructor
  · intro f
    apply Decidable.byContradiction
    intro b
    have q := Bobbin.blank x k (t+5*stride r+2+r-k) f
    rw [Nat.add_sub_of_le (by omega),a,show r+1-r=1 by omega] at q
    cases q
  intro l
  rw [Nat.sub_self,←Nat.add_assoc,e] at g
  have b := Bobbin.blank x _ (k-(t+cost r)) g
  rwa [Nat.add_sub_of_le l] at b

end Rule30.ForwardLoom.Bobbin.Orbit

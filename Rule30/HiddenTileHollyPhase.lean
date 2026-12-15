import Rule30.HiddenTileIvyBud

/-! A nine-phase traveling register. Each command protects its
entire unread western continuation. The eastern exterior is free. -/
namespace Rule30.HiddenTile.Holly
open Recurrent (frame frame_add frame_zero)
open Ivy.Bud (Stored check)

abbrev Phase := Fin 9
abbrev Key := Fin 3
abbrev Code := List Key

def width (i : Phase) : Nat := [8,10,10,10,9,10,11,10,11][i.val]!
def data (i : Phase) : Nat := [131,112,536,515,352,472,1443,704,1176][i.val]!
def act (k : Key) (i : Phase) : Phase := [[1,2,3,4,5,6,7,8,0],[8,0,5,1,6,7,4,2,7],[1,6,5,4,0,5,7,3,8]][k.val]![i.val]!
def cmds (k : Key) : List Nat := [[327684],[371829,327684,327684,327684,327684],[389105,327684,327684]][k.val]!
def Held (x y : Row) (i : Phase) := Stored x y (width i) (data i)

private def plans (k : Key) (i : Phase) : Two.Feedback.Control.Dense.Steps := [
  [(10,"33331")],
  [(10,"31333")],
  [(12,"33133")],
  [(11,"33331")],
  [(11,"33133")],
  [(11,"31333")],
  [(12,"33331")],
  [(11,"33133")],
  [(12,"33331")],
  [(10,"33331"),(13,"33331"),(14,"33331"),(15,"33331"),(16,"13333")],
  [(9,"33331"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331")],
  [(11,"33331"),(10,"33331"),(11,"33331"),(14,"33313"),(15,"13333")],
  [(10,"33313"),(12,"33133"),(11,"33133"),(12,"33331"),(13,"33331")],
  [(10,"33331"),(11,"33313"),(14,"33313"),(15,"13333"),(14,"33331")],
  [(8,"33331"),(11,"33313"),(11,"33133"),(12,"31333"),(12,"33331")],
  [(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(19,"33331")],
  [(12,"33331"),(10,"33331"),(12,"33331"),(13,"33331"),(13,"33331")],
  [(13,"33331"),(14,"33313"),(15,"13333"),(14,"33331"),(15,"33331")],
  [(11,"33313"),(12,"33331"),(13,"33331")],
  [(11,"31333"),(13,"33331"),(14,"33331")],
  [(12,"33331"),(15,"33313"),(15,"13333")],
  [(11,"33331"),(14,"33313"),(15,"33331")],
  [(10,"33331"),(11,"33133"),(12,"33331")],
  [(10,"33331"),(11,"31333"),(11,"33133")],
  [(14,"33133"),(15,"33331"),(15,"33331")],
  [(11,"33331"),(10,"33331"),(12,"33133")],
  [(11,"33331"),(12,"33331"),(11,"33133")]][9*k.val+i.val]!

set_option maxRecDepth 5000
set_option maxHeartbeats 15000000

open Two.Feedback.Control
open Routing (Op)
open Routing.Op (readied LeftEq)
open Packet (Has evolve)
open Plan.Packed (join)
open Stride (sound elapsed)

def command (q : Nat) : Op := ⟨13,19,q,12⟩
def guard (q : Nat) := decide (∀a : Fin 32,∀b : Fin 128,(command q).guard a.val b.val=true)
def batch : List Nat → Row → Row
  | [],y => y
  | q::qs,y => (command q).load (batch qs y)

theorem shielded {q : Nat} (a : guard q=true) : (command q).Safe :=
  ⟨by change 12≤13;decide,by change 19≤2*12;decide,of_decide_eq_true a⟩

variable {x y : Row} {qs : List Nat} {ps : Dense.Steps} {n a w b : Nat}

theorem route (u : qs.all guard=true)
    (h : Stored x (batch qs y) n a)
    (ok : check w b qs ps n a=true) : Stored (frame x qs.length) y w b := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [Ivy.Bud.check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h.base,h.word.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [Ivy.Bud.check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (shielded u.1) h.base
      have z : Has x (-19) 19 q := f
      have t := sound (z.append h.word) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (batch qs y) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,frame]
        congr 1
        omega
      rw [List.length_cons,Nat.add_comm,frame_add]
      exact ih u.2 ⟨e,j⟩ ok.2

set_option maxHeartbeats 150000000 in
theorem safe (k : Key) : (cmds k).all guard=true := by
  decide +revert +kernel

theorem checked (k : Key) (i : Phase) :
    check (width (act k i)) (data (act k i)) (cmds k) (plans k i) (width i) (data i)=true := by
  decide +revert +kernel

def cost : Code → Nat
  | [] => 0
  | k::ks => (cmds k).length+cost ks

def apply : Code → Phase → Phase
  | [],i => i
  | k::ks,i => apply ks (act k i)

def load : Code → Row → Row
  | [],y => y
  | k::ks,y => batch (cmds k) (load ks y)

variable {x y : Row} {i : Phase} {a b : Code}

theorem cost.add (a b : Code) : cost (a++b)=cost a+cost b := by
  induction a with
  | nil => rw [List.nil_append,cost,Nat.zero_add]
  | cons k ks ih => rw [List.cons_append,cost,cost,ih,Nat.add_assoc]

theorem apply.add (a b : Code) (i : Phase) : apply (a++b) i=apply b (apply a i) := by
  induction a generalizing i with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,apply,apply,ih]

theorem load.add (a b : Code) (y : Row) : load (a++b) y=load a (load b y) := by
  induction a with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,load,load,ih]

theorem Held.step (h : Held x (load a y) i) :
    Held (frame x (cost a)) y (apply a i) := by
  induction a generalizing x i with
  | nil => rw [cost,frame_zero];exact h
  | cons k ks ih =>
    rw [cost,apply,frame_add]
    exact ih (route (safe k) h (checked k i))

end Rule30.HiddenTile.Holly

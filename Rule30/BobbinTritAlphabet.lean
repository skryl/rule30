import Rule30.BobbinTritErase

/-! A normal form for every phase-four word in the four-block
alphabet, beyond the balanced trits and gate layouts. A mark is
either X, P, Z or the stationary Y. The formula separates every
lineage and counts the number of extra Y blocks it has produced. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Alphabet
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Maps stable joined)
set_option Elab.async false

abbrev Mark := Fin 4
abbrev Page := List Mark

def atom (a : Mark) := [X,P,Z,Y][a.val]!
def enc (v : Page) := v.flatMap atom
def active (a : Mark) : Nat := if a=3 then 0 else 1
def count : Page → Nat
  | [] => 0
  | a::v => active a+count v

def piece (d s : Digit) := copies Y ((d.val+s.val)/3)++glyph (d+s)
def trace (a : Mark) (n : Nat) :=
  if a=3 then Y else copies Y (n/3)++piece (clock a.val) (clock n)
def image (v : Page) (n : Nat) := v.flatMap (fun a => trace a n)

theorem length (a : Mark) : (atom a).length=5 := by decide +revert

theorem unique (a b : Mark) (h : atom a=atom b) : a=b := by decide +revert

theorem advances (d s : Digit) :
    Maps (piece d s) (copies Y (carry s)++piece d (s+1)) := by
  unfold Maps
  decide +revert

theorem path (a : Mark) (n : Nat) : Maps (trace a n) (trace a (n+1)) := by
  unfold trace
  by_cases e : a=3
  · rw [if_pos e,if_pos e];exact Weft.letters.1
  rw [if_neg e,if_neg e,clockNext,nextCount,blanks,List.append_assoc]
  exact joined (stable _) (advances _ _)

theorem pathLength (a : Mark) (n : Nat) :
    (trace a n).length=5*(1+if a=3 then 0 else (a.val+n)/3) := by
  have l (d s : Digit) : (piece d s).length=5*((d.val+s.val)/3+1) := by decide +revert
  unfold trace
  by_cases e : a=3
  · rw [if_pos e,if_pos e];rfl
  rw [if_neg e,if_neg e,List.length_append,copies.length,show Y.length=5 from rfl,l,clock,clock]
  dsimp only
  have q : a.val<3 := by
    have h : a.val≠3 := fun v => e (Fin.ext v)
    omega
  rw [Nat.mod_eq_of_lt q]
  omega

theorem inception (a : Mark) : trace a 0=atom a := by decide +revert

theorem opening (v : Page) : image v 0=enc v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [image,List.flatMap_cons,inception,←image,ih,enc,enc,List.flatMap_cons]

theorem shift (v : Page) (n : Nat) : Maps (image v n) (image v (n+1)) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons a v ih => exact joined (path _ _) ih

theorem growth (v : Page) (n : Nat) :
    (image v (n+3)).length=(image v n).length+5*count v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [image,image,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      ←image,←image,ih,pathLength,pathLength,count,active]
    split <;> omega

theorem persists (v : Page) (h : v≠[]) (n : Nat) : 0<(image v n).length := by
  cases v with
  | nil => contradiction
  | cons a v =>
    rw [image,List.flatMap_cons,List.length_append,pathLength]
    omega

def start (j : Nat) (v : Page) : Nat → Nat
  | 0 => j
  | n+1 => start j v n+(image v n).length

def In (x : Word) (j : Nat) (v : Page) := phase j=4 ∧ line source x j=enc v

variable {x : Word} {j : Nat} {v : Page}

theorem normal (h : In x j v) (n : Nat) :
    phase (start j v n)=4 ∧ line source x (start j v n)=image v n := by
  induction n with
  | zero => exact ⟨h.1,h.2.trans (opening _).symm⟩
  | succ n ih => exact advance ih.1 ih.2 (shift _ _)

theorem live (h : In x j v) (e : v≠[]) (t : Nat) : line source x t≠[] := by
  have l : t≤start j v t := by
    induction t with
    | zero => omega
    | succ t ih => rw [start];have := persists v e t;omega
  intro z
  have a := Bobbin.blank _ _ (start j v t-t) z
  rw [Nat.add_sub_of_le l,(normal h t).2] at a
  have b := persists v e t
  rw [a,List.length_nil] at b
  omega

def convert (d : Fifo.Digit) : Mark := [1,3,0,3,2][d.val]!

theorem blocks (v : Fifo.Tape) (h : 3∉v) : Fifo.children v=enc (v.map convert) := by
  have e : ∀d,d≠3 → Fifo.birth d=atom (convert d) := by decide
  induction v with
  | nil => rfl
  | cons d v ih =>
    simp only [List.mem_cons,not_or] at h
    rw [Fifo.children,List.flatMap_cons,←Fifo.children,ih h.2,e d (Ne.symm h.1),
      List.map_cons]
    rfl

theorem entry (x : Word) (j : Nat) (a : (Fifo.read x j).write=4) (e : 3∉(Fifo.read x j).ones) :
    In x (j+(line source x j).length) ((Fifo.read x j).ones.map convert) := by
  have q := Fifo.produced x j
  refine ⟨?_,q.trans (blocks _ e)⟩
  rw [Fifo.read,Fifo.scan.write] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Trit.Alphabet

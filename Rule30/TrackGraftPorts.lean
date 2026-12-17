import Rule30.TrackGraftLayout

/-! Five alternatives per adjacent input pair. All positions are
fixed in advance. Each bank uses distinct physical cells for every
bit of every record, including padding. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (clock stop)
set_option Elab.async false
set_option maxHeartbeats 2000000

def payload : Word := [false,true]
def machine := Track.machine payload
def table := machine.compile
def code (y b : Bool) := if y then Weave.middle (table.write true b) else Weave.letter b
def high (j : Nat) := decide (j=1 ∨ j=4)
def size (y : Bool) (j : Nat) := if y then if high j then 20 else 12 else 8
def front (y : Bool) (j : Nat) := if y then 2 else (high j).toNat

abbrev Pin := Nat × Nat
def lead (y : Bool) : Nat → Pin
  | 0 => (0,3)
  | 1 => (1,3)
  | 2 => (3,if y then 138 else 46)
  | 3 => (2,3)
  | _ => (3,if y then 3 else 0)

def extra (j : Nat) : Pin := if j=1 then (1,39) else (3,0)
def port (y : Bool) (j n : Nat) : Pin :=
  if n=front y j then lead y j
  else if y && high j && decide (n=11) then extra j
  else (4,20*j+n)
def pads (y : Bool) (j : Nat) := (List.range (size y j)).map (port y j)
def all (y : Bool) := (List.range 5).flatMap (pads y)
def sample (x : Row) (d t i : Nat) (p : Pin) := spot x (place d i p.1) t p.2
def read (x : Row) (d t i : Nat) (y : Bool) (j : Nat) :=
  (pads y j).map (sample x d t i)
def board (x : Row) (d t i : Nat) (y : Bool) :=
  (List.range 5).flatMap fun j => TrackBrake.trim (read x d t i y j)
def snapshot (x : Row) (d t n : Nat) (y : Bool) :=
  TrackBrake.fuse (fun i => board x d t i y) n

theorem disjoint (y : Bool) :
    (all y).Nodup ∧ (all y).length=(if y then 76 else 40) ∧
      (all y).all (fun p => decide (p.1<5 ∧ p.2<139))=true := by
  cases y <;> decide +kernel

theorem separate (d i j r s m n : Nat) (h : r<5) (g : s<5)
    (p : m<139) (q : n<139) :
    place d i r+↑m=place d j s+↑n ↔ i=j ∧ r=s ∧ m=n := by
  constructor
  · intro e
    have l : 139<pitch d := by unfold pitch;omega
    have c : order d (5*i+r)=order d (5*j+s) := by
      rcases (show order d (5*i+r)+1≤order d (5*j+s) ∨ order d (5*i+r)=order d (5*j+s) ∨
        order d (5*j+s)+1≤order d (5*i+r) by omega) with a|a|a
      · have u := Nat.mul_le_mul_left (pitch d) a
        rw [Nat.mul_succ] at u
        unfold place at e;omega
      · exact a
      have u := Nat.mul_le_mul_left (pitch d) a
      rw [Nat.mul_succ] at u
      unfold place at e;omega
    have o := congrArg (order d) c
    rw [involution,involution] at o
    have a : i=j := by omega
    have b : r=s := by omega
    subst i;subst s;exact ⟨rfl,rfl,by omega⟩
  rintro ⟨rfl,rfl,rfl⟩;rfl

theorem expand (y b : Bool) (j : Fin 5) :
    (List.range (size y j.val)).map (fun n =>
      if n=front y j.val then b
      else if y && high j.val && decide (n=11) then b
      else false) =
      if b then code y (high j.val) else TrackBrake.blank (size y j.val) := by
  cases y <;> cases b <;> decide +revert +kernel

theorem trim (y b : Bool) (j : Fin 5) :
    TrackBrake.trim (if b then code y (high j.val) else TrackBrake.blank (size y j.val))=
    if b then code y (high j.val) else [] := by
  cases y <;> cases b <;> decide +revert +kernel

variable {d i t : Nat} {w : Data} {p : Pair} {b : Bool}

theorem display (e : w[i]?=some p) (l : t≤stop d) (y : Bool) (j : Fin 5)
    (c : sample (load d w) d t i (lead y j.val)=b)
    (r : y=true → high j.val=true → sample (load d w) d t i (extra j.val)=b) :
    read (load d w) d t i y j.val=
      if b then code y (high j.val) else TrackBrake.blank (size y j.val) := by
  rw [read,pads,List.map_map,←expand]
  apply List.map_congr_left
  intro n h
  have g : n<20 := by
    rw [List.mem_range,size] at h
    split at h <;> first | omega | (split at h <;> omega)
  rw [Function.comp_apply,port]
  split
  · exact c
  split
  · rename_i a
    simp only [Bool.and_eq_true] at a
    exact r a.1.1 a.1.2
  exact (locations d e).2.2.2.2.bare t (20*j.val+n) l (by omega)

end Rule30.TrackGraft

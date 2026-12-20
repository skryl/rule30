import Rule30.BobbinLogicReturnBranch

/-! N+1 possible cuts of a single dormant page. The physical order
of the fields is reversed because the last live field sets the next
branch phase. Port addresses are measured from the rear. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Exact (fields operand)
set_option Elab.async false

def block (i : Nat) := packet (operand i true) (operand i false)
def cells : Nat → Nat → Tape
  | _,0 => []
  | i,n+1 => cells (i+1) n ++ block i ++ header

def root (f : Table) (n : Nat) := packet (decoder n f) [] ++ header
def disk (f : Table) (n : Nat) := root f n ++ cells 0 n

theorem header.idle : Idle header := by
  intro i g
  simp [header] at g
  exact .inl g

theorem cells.idle (i n : Nat) : Idle (cells i n) := by
  induction n generalizing i with
  | zero => simp [Idle,cells]
  | succ n h => exact ((h _).append (packet.idle _ _)).append header.idle

theorem disk.idle (f : Table) (n : Nat) : Idle (disk f n) :=
  ((packet.idle _ _).append header.idle).append (cells.idle _ _)

theorem cells.join (i n m : Nat) :
    cells i (n+m)=cells (i+n) m ++ cells i n := by
  induction n generalizing i with
  | zero => simp [cells]
  | succ n h =>
    rw [Nat.succ_add,cells,h,cells.eq_2 i n,show i+1+n=i+(n+1) by omega]
    simp only [List.append_assoc]

theorem prior (i n : Nat) :
    Sends late (cells i n) late (fields i (List.replicate n true)) := by
  induction n generalizing i with
  | zero => exact Sends.empty _
  | succ n h =>
    have a := ((h (i+1)).join (left (operand i true) (operand i false))).join
      (show Sends late header late [] by unfold Sends;decide +kernel)
    rw [List.append_nil] at a
    rw [List.replicate_succ,fields]
    exact a

theorem later (i n : Nat) :
    Sends early (cells i n) early (fields i (List.replicate n false)) := by
  induction n generalizing i with
  | zero => exact Sends.empty _
  | succ n h =>
    have a := ((h (i+1)).join (right (operand i true) (operand i false))).join
      (show Sends early header early [] by unfold Sends;decide +kernel)
    rw [List.append_nil] at a
    rw [List.replicate_succ,fields]
    exact a

def prefixAt (f : Table) (n k : Nat) := root f n ++ cells (n-k) k
def after (n k : Nat) := cells 0 (n-k)
def chosen (f : Table) (n k : Nat) := prefixAt f n k ++ [3] ++ after n k
def choices (n k : Nat) : Word := List.replicate (n-k) false ++ List.replicate k true

variable {n k : Nat}

theorem partition (f : Table) (e : k≤n) :
    disk f n=prefixAt f n k++after n k := by
  have h := cells.join 0 (n-k) k
  rw [Nat.sub_add_cancel e,Nat.zero_add] at h
  rw [disk,h,prefixAt,after,List.append_assoc]

theorem combined (i : Nat) (u v : Word) :
    fields i (u++v)=fields (i+u.length) v++fields i u := by
  induction u generalizing i with
  | nil => simp [fields]
  | cons b u h =>
    rw [List.cons_append,fields,h,fields.eq_2 i b u,List.length_cons,
      show i+1+u.length=i+(u.length+1) by omega,List.append_assoc]

theorem setup (f : Table) (n k : Nat) :
    turns ⟨0,chosen f n k⟩ 7=⟨1,decoder n f++fields 0 (choices n k)⟩ := by
  have a := (left (decoder n f) []).join (show Sends late header late [] by unfold Sends;decide +kernel)
  rw [List.append_nil] at a
  have h := split (a.join (prior (n-k) k)) (later 0 (n-k))
  rw [choices,combined,List.length_replicate,Nat.zero_add,←List.append_assoc]
  exact h

def delay (n : Nat) := 7+5*(n+1)

theorem dispatch (f : Table) (e : k≤n) :
    turns ⟨0,chosen f n k⟩ (delay n)=f k := by
  have h := select f (choices n k)
  have l : (choices n k).length=n := by
    rw [choices,List.length_append,List.length_replicate,List.length_replicate,Nat.sub_add_cancel e]
  have c : (choices n k).count true=k := by simp [choices,List.count_eq_zero]
  rw [l,c] at h
  rw [delay,turns.add,setup,h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return

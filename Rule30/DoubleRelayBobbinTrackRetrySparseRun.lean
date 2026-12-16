import Rule30.DoubleRelayBobbinTrackRetrySparse

/-! A one-column stream of actual heads. The two sparse dates per
command are fixed before the input arrives. The stored state is a
time cursor and a tail address, updated from the observed head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column)
set_option Elab.async false

variable (p : CTS.Program) (g width : Nat) (C : Column)
local notation "Q" => Queue.panel p

def cursor : Nat → Reader.Cursor
  | 0 => ⟨0,3*width⟩
  | n+1 =>
    let c := cursor n
    Reader.move Q (Reader.register p) (3*n) c (atSite p g C (3*n) c.nominal)

def read (n : Nat) := atSite p g C (3*n) (cursor p g width C n).nominal

def Agrees (D : Column) (n : Nat) := ∀i,i≤n →
  C (tick p g (3*i+1))=D (tick p g (3*i+1)) ∧
  C (tick p g (3*i+2))=D (tick p g (3*i+2))

theorem ordered (n : Nat) :
    tick p g (3*n+1)<tick p g (3*n+2) ∧ tick p g (3*n+2)<tick p g (3*(n+1)+1) := by
  unfold tick
  exact ⟨Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _,
    Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _⟩

theorem cursor_sparse {D : Column} {n : Nat} (h : Agrees p g C D n) :
    cursor p g width C n=cursor p g width D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : Agrees p g C D n := fun i r => h i (by omega)
    obtain ⟨a,b⟩ := v n (Nat.le_refl _)
    rw [cursor,cursor,ih v]
    simp only [only_two p g a b]

theorem read_sparse {D : Column} {n : Nat} (h : Agrees p g C D n) :
    read p g width C n=read p g width D n := by
  obtain ⟨a,b⟩ := h n (Nat.le_refl _)
  rw [read,read,cursor_sparse _ _ _ _ h,only_two p g a b]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => column (seat g X)

theorem launch (n : Nat) :
    Queue.launch 0 w+elapsed p w n/(Q).P=Queue.launch (3*n) (tape p w n) := by
  induction n with
  | zero => rw [elapsed,Nat.zero_div,Nat.add_zero,Nat.mul_zero];rfl
  | succ n ih =>
    rw [elapsed,Nat.add_mul_div_left _ _ (show 0<(Q).P from (Q).e.positive (Q).i),←Nat.add_assoc,
      ih,interval,Nat.mul_succ 3 n,tape_next]

theorem current (n : Nat) : atSite p g F (3*n) (elapsed p w n)=(tape p w n).head? := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  exact atSite_correct p g (launch p w n)

theorem cursor_at (n : Nat) :
    cursor p g w.length F n=⟨elapsed p w n,Queue.limit (3*n) (tape p w n)⟩ := by
  induction n with
  | zero => rw [cursor,elapsed,Nat.mul_zero,Queue.limit,Nat.zero_add];rfl
  | succ n ih =>
    rw [cursor,ih]
    dsimp only
    rw [current,Reader.moved,elapsed,Nat.mul_succ 3 n,tape_next]

theorem read_correct (w : Word) (g n : Nat) : read p g w.length (column (seat g ((Queue.code p).row w))) n=(tape p w n).head? := by
  rw [read,cursor_at]
  exact current p g w n

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse

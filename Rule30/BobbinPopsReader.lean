import Rule30.BobbinPopsPacket
import Rule30.Cascade

/-! A finite-state reader of a periodic display has a quantitative command budget. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

variable {y : Packets} {B M P : Nat} {α : Type}

theorem Aligned.silent (e : Aligned y i j) (a : i<j)
    (b : count y i=count y j) (k : Nat) : count y k≤count y j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k≤j
    · exact count.mono y l
    have d := e.offsets (k-j)
    rw [Nat.add_sub_of_le (by omega)] at d
    have := ih (i+(k-j)) (by omega)
    omega

theorem Growing.packetBound (g : Growing w) (d : Matches y (read w t) h)
    (a : i<j) (e : Aligned y i j) :
    h<(read w t).ones.length+3*count y j := by
  have q := count.mono y (Nat.le_of_lt a)
  by_cases b : count y i=count y j
  · obtain ⟨k,l⟩ := d.1
    have := e.silent a b k
    have u := List.length_pos_iff.mpr (g.live t)
    omega
  obtain ⟨k,l,m⟩ := g.separate t (show count y i<count y j by omega)
  by_cases c : count y j+k<h
  · exact False.elim (m (e.cross a d c))
  omega

structure Reader (α : Type) (M : Nat) where
  start : Fin M
  move : Fin M → α → Fin M
  emit : Fin M → α → Tape

def Reader.state (R : Reader α M) (x : Nat → α) : Nat → Fin M
  | 0 => R.start
  | k+1 => R.move (R.state x k) (x k)

def Reader.output (R : Reader α M) (x : Nat → α) : Packets :=
  fun k => R.emit (R.state x k) (x k)

def Reader.Limit (R : Reader α M) (B : Nat) :=
  ∀ q x,(R.emit q x).length≤B

variable {x : Nat → α}

theorem Reader.collision (R : Reader α M) (p : ∀ k,x (k+P)=x k) (a : 0<P) :
    ∃ i j,i<j ∧ j≤M*P ∧ Aligned (R.output x) i j := by
  obtain ⟨i,j,l,b,d⟩ := Cascade.duplicate M
    (fun r => (R.state x (r*P)).val) (fun r => (R.state x (r*P)).isLt)
  refine ⟨i*P,j*P,Nat.mul_lt_mul_of_pos_right l a,Nat.mul_le_mul_right _ b,?_⟩
  have per (q k : Nat) : x (q*P+k)=x k := by
    induction q with
    | zero => rw [Nat.zero_mul,Nat.zero_add]
    | succ q ih => rw [Nat.succ_mul,show q*P+P+k=q*P+k+P by omega,p,ih]
  have same (k : Nat) : R.state x (i*P+k)=R.state x (j*P+k) := by
    induction k with
    | zero => exact Fin.ext d
    | succ k ih => rw [Nat.add_succ,Nat.add_succ,state,state,ih,per,per]
  intro k
  rw [output,output,same,per,per]

theorem Growing.readerBound (g : Growing w) (R : Reader α M)
    (p : ∀ k,x (k+P)=x k) (a : 0<P) (b : R.Limit B)
    (d : Matches (R.output x) (read w t) h) :
    h<(read w t).ones.length+3*(M*P*B) := by
  obtain ⟨i,j,l,z,e⟩ := R.collision p a
  have u := g.packetBound d l e
  have v := count.bound (y:=R.output x) (fun _ => b _ _) j
  have := Nat.mul_le_mul_right B z
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Pops

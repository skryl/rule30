import Rule30.BobbinLogicReturnCyclerTwinWatchRows

/-! Scan one head bit at every individual command, including
every window that crosses a sweep boundary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def record (w : Word) : Nat → Mode
  | 0 => 0
  | t+1 => match (line source w t).head? with
    | none => record w t
    | some b => advance (record w t) b

def Sees (w : Word) (t : Nat) : Word → Prop
  | [] => True
  | b::x => (line source w t).head?=some b ∧ Sees w (t+1) x

variable {w x y : Word} {t : Nat}

theorem atFront (e : line source w t=x++y) : Sees w t x := by
  induction x generalizing t y with
  | nil => exact True.intro
  | cons b x ih =>
    have g := sweep (x:=[b]) (y:=x++y) e
    rw [List.append_assoc] at g
    exact ⟨by rw [e];rfl,ih g⟩

theorem consume (e : Sees w t x) : record w (t+x.length)=run (record w t) x := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show t+(x.length+1)=t+1+x.length by omega,ih e.2,record,e.1]
    rfl

theorem stays (e : record w t=6) (k : Nat) : record w (t+k)=6 := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Nat.add_succ,record,ih]
    split <;> rfl

theorem sweepRecord (w : Word) (i : Nat) :
    record w (stamp w (i+1))=run (record w (stamp w i)) (line source w (stamp w i)) :=
  consume (atFront (List.append_nil _).symm)

def after (w : Word) (i : Nat) := record w (stamp w (i+1))

theorem successor (w : Word) (i : Nat) :
    after w (i+1)=run (after w i) (children (turns (scan 0 w) i).ones) := by
  rw [after,sweepRecord]
  have h : line source w (stamp w (i+1))=children (turns (scan 0 w) i).ones := by
    rw [stamp,produced,Fifo.exact]
  rw [h]
  rfl

theorem allRows (n y j i : Nat) (e : i<7) :
    Clean (start i) (turns (scan 0 (input n (5*y))) (7*j+i)).ones (start (i+1)) := by
  cases j with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,input,Energy.install]
    exact every n y i e
  | succ j =>
    rw [turns.add,←Fifo.exact,retained]
    exact regular n i e

theorem cycle (n y j : Nat) : Bound false (after (input n (5*y)) (7*j)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,after,sweepRecord]
    have i : line source (input n (5*y)) (stamp (input n (5*y)) 0)=input n (5*y) := rfl
    rw [i,stamp,record,input,startup]
    exact Or.inl rfl
  | succ j ih =>
    have a (i : Nat) (e : i≤7) : Bound (start i) (after (input n (5*y)) (7*j+i)) := by
      induction i with
      | zero => exact ih
      | succ i f =>
        rw [←Nat.add_assoc,successor]
        exact (allRows n y j i e).sound (f (by omega))
    rw [Nat.mul_succ]
    exact a 7 (by decide)

theorem monotone (w : Word) (k l : Nat) : stamp w k≤stamp w (k+l) := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih =>
    rw [Nat.add_succ,stamp]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem later (n y j : Nat) : j≤stamp (input n (5*y)) (7*j+1) := by
  let w := input n (5*y)
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have l : 0<(line source w (stamp w (7*j+1))).length := by
      have h := quietAt n y j
      apply List.length_pos_iff.mpr
      intro e
      change (line source w _)[2]?=some false at h
      rw [e] at h
      contradiction
    have z : j+1≤stamp w (7*j+1+1) := by
      rw [stamp]
      exact Nat.add_le_add ih l
    rw [show 7*(j+1)+1=7*j+1+1+6 by omega]
    exact Nat.le_trans z (monotone _ _ _)

theorem silent (n y t : Nat) : ¬Sees (input n (5*y)) t pattern := by
  intro e
  let z := t+pattern.length
  have a : record (input n (5*y)) z=6 := (consume e).trans (caught _)
  have v := later n y z
  have b := stays a (stamp (input n (5*y)) (7*z+1)-z)
  rw [Nat.add_sub_of_le v] at b
  have q := cycle n y z
  rw [after,b] at q
  exact (show ¬Bound false 6 by decide) q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch

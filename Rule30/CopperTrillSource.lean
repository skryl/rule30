import Rule30.CopperTrillInputs

/-! Even parity reaches the recurrent singleton. Odd parity stays live in wider sweeps forever. A single width-only alignment covers all eight cases. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

variable {h : Nat} {u : Pins} {w : Word}

theorem fat (a : even u=false) (i : Nat) : 2≤level u i := by
  obtain ⟨v,b⟩ := avoids u a
  have l : 0<turns u ∧ loop u+turns u≤12 := by
    unfold loop turns;split <;> decide
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases z : i<12
    · exact b ⟨i,z⟩
    let j := i-(loop u+turns u)
    have f : i=loop u+turns u+j := by unfold j;omega
    have t : loop u+j<i := by unfold j;omega
    have p : runM u i=runM u (loop u+j) := by
      unfold runM at v ⊢
      rw [f,Weave.Machine.advance,v,←Weave.Machine.advance]
    rw [level,p]
    exact ih _ t

theorem broad (g : Input h u w) (a : even u=false) (i : Nat) :
    2≤(m.state (false,w) i).2.length := by
  by_cases b : i<h
  · have e : w.length≤2^i*(m.state (false,w) i).2.length := Track.Latch.wide P (false,w) i
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt b)
    rw [g.width] at e
    have := Nat.two_pow_pos h
    apply Nat.le_of_not_gt
    intro z
    have f := Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ z))
    rw [Nat.mul_one] at f
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [Weave.Machine.advance,(lower g).1]
  exact fat a j

theorem early (g : Input h u w) (a : even u=true) :
    Carillon.Locked P w (initialPad h+entrance u) := by
  obtain ⟨c,e⟩ := enters u a
  rw [Carillon.Locked,Code.plus,(lower g).2,←e]
  exact (m.reached (initial u) 6).trans (congrArg (Weave.start m.compile) c)

theorem locks (g : Input h u w) (a : even u=true) :
    Carillon.Locked P w (begin h) := by
  have z : entrance u=880 ∨ entrance u=1320 := by
    unfold entrance;split
    · exact Or.inr rfl
    split <;> decide
  have d := early g a
  rcases z with z|z
  · rw [z] at d
    rw [begin,show initialPad h+1320=initialPad h+880+40*11 by omega]
    exact Carillon.shift d _
  rwa [begin,←z]

theorem choice (g : Input h u w) :
    (∃k,Track.Triple (Track.Latch.initial P w) k) ↔ even u=true := by
  constructor
  · rintro ⟨k,v⟩
    cases a : even u
    · exact False.elim (Track.Latch.quiet P _ (broad g a) k v)
    rfl
  intro a
  exact ⟨_,Track.Latch.sample _ (locks g a)⟩

theorem recurrent (g : Input h u w) (i : Nat) :
    Track.Triple (Track.Latch.initial P w) (begin h+i) ↔ even u=true ∧ i%40=0 := by
  by_cases z : even u=true
  · rw [and_iff_right z]
    have q := locks g z
    constructor
    · intro v
      have y := Track.Triple.later q (Nat.le_add_right _ _) v
      rw [Nat.add_sub_cancel_left,Track.Latch.triple_iff] at y
      exact y
    intro y
    obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero y
    exact Track.Latch.sample _ (Carillon.shift q d)
  exact iff_of_false (fun d => z ((choice g).mp ⟨_,d⟩)) (fun d => z d.1)

end Rule30.Copper.Trill

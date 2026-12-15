import Rule30.WatchHeadCanalDuplexDecoy

/-! Characterization of every single-operand intervention, including
all the apparently harmless ones on a high decoy. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost)
open Cable.Duplex (Response change valid Pair Program)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

theorem equal_at {us vs : Program} (p : Pair) (a : valid us=true)
    (b : valid vs=true) {i : Nat} (l : i<(us++p::vs).length) (w : i≠us.length) :
    (us++p::vs)[i].1=(us++p::vs)[i].2 := by
  rw [valid,List.all_eq_true] at a b
  by_cases g : i<us.length
  · rw [List.getElem_append_left g]
    exact beq_iff_eq.mp (a _ (List.getElem_mem g))
  rw [List.getElem_append_right (Nat.le_of_not_gt g)]
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i-us.length≠0 by omega)
  simp only [e,List.getElem_cons_succ]
  exact beq_iff_eq.mp (b _ (List.getElem_mem _))

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem blocked (i : Nat) (l : i<count B xs n) (w : i≠delay xs n) (j : Bool) :
    Silent (edited B xs n b i j) (time xs n+9*i) := by
  let vs := trials B xs n b
  have r : i<vs.length := by
    rw [show vs=trials B xs n b from rfl,normal,Cable.Duplex.length];exact l
  have v : vs[i].1=vs[i].2 := by
    dsimp only [vs]
    simp only [pairs B xs n b a]
    exact equal_at _ (diagonal_ok _) (Cable.Duplex.matched ..) _ (fun e => w (e.trans (offsetLength xs n)))
  have e := List.take_append_drop i vs
  rw [List.drop_eq_getElem_cons r] at e
  have f := replace B xs n b a e.symm (List.length_take_of_le (Nat.le_of_lt r)) j
  apply f.2.2
  have z : ((change vs[i] j).1 == (change vs[i] j).2)=false := by
    have g : ∀p : Pair, p.1=p.2 → ((change p j).1 == (change p j).2)=false := by
      rintro ⟨c,d⟩
      cases c <;> cases d <;> cases j <;> decide
    exact g _ v
  rw [valid,List.all_append,List.all_cons,z,Bool.false_and,Bool.and_false,Bool.and_false]

theorem selective (i : Nat) (l : i<count B xs n) (j : Bool) :
    let y := edited B xs n b i j
    let active := mode xs=true ∧ b=false ∧ i=delay xs n
    (Prefix.alarm.eventually y ↔ active) ∧ ((∃t,lost y t) ↔ active) ∧
    (¬active → Silent y (time xs n+9*i)) := by
  by_cases g : i=delay xs n
  · subst i
    have f := effect B xs n b a j
    simp only [Response,Bool.and_eq_true,Bool.not_eq_true'] at f
    refine ⟨by simpa using f.1,by simpa using f.2.1,?_⟩
    intro h
    exact f.2.2 (Bool.eq_false_iff.mpr (by simpa using h))
  have z := blocked B xs n b a i l g j
  exact ⟨iff_of_false z.1 (fun h => g h.2.2),iff_of_false z.2.1 (fun h => g h.2.2),fun _ => z⟩

end Rule30.SparseTag.Tide.Duplex.Challenge

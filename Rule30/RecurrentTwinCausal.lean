import Rule30.RecurrentTwinArchive

/-!
Each operand can be varied and so can the result. Even the
comparison run has a physical copy of the actual target and
operands on every subsequent board. A single output change travels
through all following enabled gates and stops at the first reset.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet route)

theorem measured (cs : List Pair) (a b : Bool) (h : Edits) (n i : Nat) (le : i ≤ n) :
    let z := test sparse cs a b h n
    let f := Ruler.frame z 37 (lamp sparse i)
    f = (z (cell sparse i) ^^ law (record sparse z i)) ∧ readout sparse z i = f := by
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · obtain ⟨p,d,q⟩ := past cs a b h n i lt
    have t := saved cs a b h n i lt
    have swap (u v w : Bool) : (u ^^ v ^^ w) = (u ^^ w ^^ v) := by decide +revert +kernel
    dsimp only
    rw [p,d,q,t,history,sent,swap]
    exact ⟨rfl,rfl⟩
  subst n
  have r := (both_controls sparse cs a b h i).1.marked (h.pair i)
  rw [← here] at r
  have u := r.report
  unfold zoom at u
  rw [Line.translated_right] at u
  exact ⟨u,(intervention sparse cs a b h i).2.1.trans u.symm⟩

theorem target_change (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) (e : Bool) :
    let z := board s cs a b i
    let t := Dual.mark z (cell s i) e
    readout s t i = ((z (cell s i) ^^ e) ^^ law (record s z i)) := by
  have swap (u v w : Bool) : (u ^^ v ^^ w) = (u ^^ w ^^ v) := by decide +revert +kernel
  dsimp only
  rw [readout,right_change,show Ruler.frame (board s cs a b i) (65-stage (route i)) (cell s i) =
    readout s (board s cs a b i) i by rfl,(transfers s cs a b i).1,swap]

def pulse (j : Nat) : Edits := ⟨fun _ => quiet,fun k => decide (j=k)⟩

private theorem p0 (j i : Nat) : (pulse j).pair i = quiet := rfl
private theorem p1 (j i : Nat) : (pulse j).result i = decide (j=i) := rfl

def reaches (cs : List Pair) (i : Nat) : Nat → Bool
  | 0 => true
  | k+1 => reaches cs i k && (digit cs (i+k+1)).1

theorem clean_history (cs : List Pair) (a b : Bool) {j i : Nat} (le : i ≤ j) :
    history cs a b (pulse j) i = state cs a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,ih (by omega),sent,p0,p1,quiet_result,tag_correct,decide_eq_false (by omega),
      Bool.xor_false,state]

theorem difference (cs : List Pair) (a b : Bool) (j k : Nat) :
    history cs a b (pulse j) (j+k+1) = (state cs a b (j+k+1) ^^ reaches cs j k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,history,clean_history _ _ _ (Nat.le_refl j),sent,p0,p1,quiet_result,
      tag_correct,state,reaches,decide_eq_true rfl]
  | succ k ih =>
    have move (c g z r : Bool) :
        (z ^^ !(c && (g ^^ r))) = ((z ^^ !(c && g)) ^^ (r && c)) := by decide +revert +kernel
    rw [show j+(k+1)=j+k+1 by omega,history,ih,sent,p0,p1,quiet_result,tag_correct,
      decide_eq_false (by omega),Bool.xor_false,move,reaches]
    rfl

theorem no_reset (cs : List Pair) {j : Nat} (le : cs.length ≤ j+1) (k : Nat) :
    reaches cs j k = true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reaches,exhausted _ (by omega),ih];rfl

theorem permanent (s : Schedule) (cs : List Pair) (a b : Bool) {j : Nat}
    (le : cs.length ≤ j+1) (k : Nat) :
    let n := j+k+1
    before s cs a b (pulse j) n (high s n) = !(board s cs a b n (high s n)) := by
  have p := (congrArg Prod.snd (both_controls s cs a b (pulse j) (j+k+1)).2.1).trans
    (decoded _ _ _).2
  have q := (congrArg Prod.snd (contact s cs a b (j+k+1))).trans (decoded _ _ _).2
  rw [difference,no_reset _ le,Bool.xor_true,← q] at p
  exact p

end Rule30.Recurrent.Twin

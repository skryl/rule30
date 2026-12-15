import Rule30.DoubleRelayAltInput

/-!
Read both unbounded amounts from one present row. A rail is counted
only until its first absent unit, so the two rails may be reused for
the same residual after the first depletion. The conserved quantity
identifies the accumulated transfer without consulting any past rows.
-/
namespace Rule30.Two.RelayTrack
open Recurrent
open Choice (board center distance bound)

open Ferry (Job Valid unit probe readJob identify)
variable {r : Row} {n d s k : Nat} {j : Job} {g : Bool} {m : Mask}

theorem Ready.units (a : Ready m r n j g d) (b : Bool) (i : Nat) (l : i≤j.track b) :
    unit (run (board r n d) (1040*i)) (center n d-480*i) b=decide (i<j.track b) := by
  induction i generalizing r n j g with
  | zero =>
    obtain ⟨p,q,_,_⟩ := a.launch
    have x := (Choice.positioned r n d 0 (-13)).trans p
    have y := (Choice.positioned r n d 0 (-11)).trans q
    cases b <;> cases j <;> simp [unit,Int.sub_eq_add_neg,x,y,Job.a,Job.track,Choice.code,
      Nat.pos_iff_ne_zero]
  | succ i ih =>
    have h := j.height b
    have e := a.exactSize
    cases n with
    | zero => omega
    | succ n =>
      have p := j.fall b (by omega)
      have u := ih a.next (by omega)
      rw [p] at u
      rw [Nat.mul_succ,Nat.add_comm _ 1040,run_add,Choice.turn,
        show center (n+1) d-480*↑(i+1:Nat)=center n d-480*i by unfold center distance;omega,u]
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

private theorem count_eq {f : Nat → Bool} {h : Nat} (m : Nat) (l : h≤m)
    (e : ∀ i≤h, f i=decide (i<h)) : Feedback.count f m=h := by
  induction m generalizing f h with
  | zero => rw [Feedback.count];omega
  | succ m ih =>
    rw [Feedback.count,e _ (by omega)]
    cases h with
    | zero => rfl
    | succ h =>
      rw [if_pos (decide_eq_true (by omega)),ih (h:=h) (by omega) (by
        intro i u;rw [e _ (by omega)];simp)]
      omega

theorem Ready.level (a : Ready m r n j g d) (t : Nat) (p : t=0 ∨ t=5) (b : Bool) :
    Ferry.level (run (board r n d) t) (center n d) t b=j.track b := by
  apply count_eq
  · have := j.height b
    have e := a.exactSize
    unfold bound center distance;omega
  intro i l
  rw [Ferry.probe]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    have x := (Choice.positioned r n d 5 (-9)).trans a.checks.1
    have y := (Choice.positioned r n d 5 (-7)).trans a.checks.2.1
    cases b <;> cases j <;> simp [Int.sub_eq_add_neg,x,y,Job.a,Job.track,Choice.code,
      Nat.pos_iff_ne_zero]
  rename_i h
  rw [← run_add,show t+(1040*i-t)=1040*i by omega,a.units b i l]

theorem Ready.readJob (a : Ready m r n j g d) (v : Valid s k j) (t : Nat) (p : t=0 ∨ t=5) :
    Ferry.readJob (run (board r n d) t) (center n d) t s k=j := by
  rw [Ferry.readJob,a.level _ p,a.level _ p]
  cases j <;> simp only [identify,Job.track,Valid,if_true,if_false,Bool.false_eq_true] at * <;>
    split <;> first | rfl | omega | congr 1 <;> omega

end Rule30.Two.RelayTrack

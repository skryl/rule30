import Rule30.TagRelayDialRead

/-! A rolling detector on the entire sensor history. At every tick
it reads the last period, including that tick. It stays low while a
full period is unavailable. No clock is supplied to the detector. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly HiddenTile.Holly.Home
open Veto (alert done endTime)
open Permit (Trace)

def lit (r : Trace) (t : Nat) :=
  decide (period≤t+1) &&
    ((scan (block r (t+1-period))).getD (0,false)).2

variable {x : Row} {r s : Nat} {a b : Bool}

theorem Segment.light {u : Trace} {f : Nat → Value} {d n t : Nat}
    (g : Segment (column u) f d n) (l : d≤16454) (h : within d n (t+1-period)) :
    lit u t=true ↔ period≤t+1 ∧ f (index d (t+1-period))=4 := by
  rw [lit,block,g.decode l h]
  simp

theorem rolling (g : Veto.Loaded (run x 78) r s a b) (t : Nat) :
    lit (run x) t=true ↔ 78+mark (done r s)≤t ∧ alert a b=true := by
  rw [(station g t).light (by decide) (by unfold within period;omega),
    Veto.stateAt,Veto.flagged]
  by_cases b : period≤t+1
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le b
    rw [and_iff_right b,e,Nat.add_sub_cancel_left]
    unfold index mark period Veto.done
    unfold period at e
    exact and_congr (by omega) Iff.rfl
  apply iff_of_false (fun h => b h.1)
  intro v
  have q := v.1
  unfold mark period Veto.done at q
  unfold period at b
  omega

theorem fixed (r s q : Nat) (a b : Bool) (t : Nat)
    (l : t<78+endTime r s+period*(q+1)+902) :
    lit (run ((Veto.Prefix.encode q).row (Veto.seed r s a b))) t=true ↔
      78+mark (done r s)≤t ∧ alert a b=true := by
  rw [Veto.Prefix.actual]
  have h := Veto.Prefix.installed r s (done r s+q) a b
  have w := finite (Stock.Ready.history h) (r:=run (Veto.Prefix.board r s (done r s+q) a b))
    (run_add _ 78)
  rw [w.light (by decide) (by unfold within endTime period at *;omega),
    Veto.Prefix.labels,Veto.flagged]
  by_cases b : period≤t+1
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le b
    rw [and_iff_right b,e,Nat.add_sub_cancel_left]
    unfold index mark period Veto.done
    unfold period at e
    exact and_congr (by omega) Iff.rfl
  apply iff_of_false (fun h => b h.1)
  intro v
  have q := v.1
  unfold mark period Veto.done at q
  unfold period at b
  omega

end Rule30.TagRelay.Dial

import Rule30.TrackSpoolSpindleAxleStationContact

/-!
A trial begins at any tick u through launch T. Agreement to the west
through the initial cone to site zero, and the later trace from one
launch, suffice to prove both outcomes including permanent exclusion.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open Ruler (frame)
open HiddenTile.Restart (Bar Past)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600

structure Test (y : Row) (T u n : Nat) (d : Bool) : Prop where
  aligned : Beats T
  early : u≤T
  start : ∀i : Int,i≤↑(T-u:Nat) → y i=run (close (cutoff T n) clock) u i
  after : ∃L z,Launch z 0 L (!d) ∧ ∀v : Nat,v≤12*stepsTo T n+10 →
    run y (T-u+v) 0=frame z v (point T n-↑(T+v:Nat))

variable {y : Row} {T u n t : Nat} {d : Bool}

theorem Test.contact (h : Test y T u n d) (i : Nat) (l : i≤10) :
    run y (T-u+12*stepsTo T n+i) 0=strike (!d) i := by
  obtain ⟨_,_,g,f⟩ := h.after
  rw [Nat.add_assoc,f _ (by omega),←Nat.add_assoc]
  exact arrival h.aligned g n i l

theorem Test.detects (h : Test y T u n true) :
    hit y (T-u+12*stepsTo T n+7) := by
  rw [hit,Nat.add_assoc _ 7 1,Nat.add_assoc _ 7 2,Nat.add_assoc _ 7 3,
    h.contact _ (by decide),h.contact _ (by decide),
    h.contact _ (by decide),h.contact _ (by decide)]
  decide

theorem Test.idle (h : Test y T u n false) (e : u+t≤cutoff T n) :
    run y t 0=run clock (u+t) 0 := by
  by_cases a : t≤T-u
  · rw [←front (r:=cutoff T n) (y:=clock) (by omega),run_add]
    exact light_cone (fun i _ l => h.start i (by omega))
  have b := h.early
  obtain ⟨_,z,g,f⟩ := h.after
  let v := t-(T-u)
  have l : v≤12*stepsTo T n+10 := by unfold v;unfold cutoff at e;omega
  have w := (f v l).trans (late h.aligned g n v l)
  rwa [show T-u+v=t by unfold v;omega,show T+v=u+t by unfold v;omega] at w

theorem Test.agree (h : Test y T u n false) (e : u+t≤cutoff T n) (i : Int) (l : i≤0) :
    run y t i=run (close (cutoff T n) clock) (u+t) i := by
  induction t generalizing i with
  | zero => exact h.start i (by omega)
  | succ t ih =>
    by_cases a : i=0
    · rw [a,front (by omega),h.idle e]
    rw [←Nat.add_assoc,run,step,run,step,ih (by omega) _ (by omega),
      ih (by omega) _ l,ih (by omega) _ (by omega)]

theorem Test.wall (h : Test y T u n false) : Past (run y (cutoff T n-u)) 1 := by
  have a := h.early
  have l : u≤cutoff T n := by unfold cutoff;omega
  have g := (h.idle (t:=cutoff T n-u) (by omega)).symm
  rw [Nat.add_sub_of_le l,show cutoff T n-u=T-u+12*stepsTo T n+10 by unfold cutoff;omega,
    h.contact _ (by decide)] at g
  have b : Quiet clock (cutoff T n) :=
    ⟨fun _ _ _ _ => rfl,g.trans (by decide)⟩
  intro i e
  rw [h.agree (by omega) _ (by omega),Nat.add_sub_of_le l]
  exact b.ends _ e

theorem Test.steady (h : Test y T u n false) (l : cutoff T n-u≤t) : run y t 0=true := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  have a : Bar (run y (cutoff T n-u)) 0 (-↑v) 0 := fun _ _ e=>h.wall _ (by omega)
  rw [run_add]
  simpa only [Nat.zero_add] using a.move (by decide) v 0 (by omega) (by omega)

theorem Test.quiet (h : Test y T u n false) : ¬reports y := by
  rintro ⟨t,z⟩
  by_cases l : cutoff T n-u≤t+3
  · exact Bool.noConfusion ((h.steady l).symm.trans z.2.2.2)
  rw [hit,h.idle (by omega),h.idle (by omega),h.idle (by omega),h.idle (by omega),
    ←Nat.add_assoc _ t 1,←Nat.add_assoc _ t 2,←Nat.add_assoc _ t 3] at z
  exact silent _ z

theorem Test.result (h : Test y T u n d) : reports y ↔ d=true := by
  cases d
  · exact iff_of_false h.quiet (by decide)
  exact iff_of_true ⟨_,h.detects⟩ rfl

end Rule30.TrackSpool.Spindle.Axle.Station

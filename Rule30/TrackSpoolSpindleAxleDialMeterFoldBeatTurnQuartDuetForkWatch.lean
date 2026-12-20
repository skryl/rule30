import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkLink

/-!
A fixed detector for a repeated physical register test.
Every 4,096 western instructions, read the prediction exactly three
ticks after the corresponding eastern visit. All other instructions
are identity. The detector, locations, backgrounds and schedule are
independent of the input.

The input *fans out* at initialization. This detects an exact orbit
property of a finite controller by computing a copy of its predicate.
No causation by the later eastern visit is claimed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Rule30.LampStop.Borrow.Toggle
open Rule30.LampStop.Borrow.Toggle.Contact.Fork (rim)
set_option maxRecDepth 7300
set_option maxHeartbeats 4000000

def listen : Write.Script := fun n =>
  if n%4096=1023 then .read else .change Write.idle
def watch (B G H : Bool) := link (Contact.script listen) 42 B G H true true
def check (j : Nat) := 3+12*j
def report (j : Nat) := duration (check j)+3

theorem held (b : Bool) (n : Nat) : Write.state listen b n=b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Write.state,ih,listen]
    split <;> cases b <;> rfl

theorem even (b : Bool) : rotate b 42=b := by cases b <;> decide +kernel

variable (B G H : Bool)

theorem west :
    ∃a q:Nat,0<q ∧ ∀i:Int,i≤ -48-↑a → watch B G H (i-↑q)=watch B G H i := by
  have p : ∀k,0≤k → listen (k+4096)=listen k := by
    intro k _
    rw [listen,listen,show (k+4096)%4096=k%4096 by omega]
  obtain ⟨a,q,h,_,e⟩ := (landed (Contact.script listen) 42 B G H true true).periodic
    (by decide : 0<4096) p
  exact ⟨a,q,h,e⟩

theorem clock (t : Nat) :
    Probe.detector.fires (Rule30.run (watch B G H) t) ↔
    gate B G H true true=true ∧ ∃j,t=report j := by
  rw [watch,stationary]
  constructor
  · rintro ⟨n,e,l,p⟩
    rw [held,even] at p
    refine ⟨p,n/4096,?_⟩
    have u : n%4096=1023 := by
      rw [listen] at l
      split at l
      · assumption
      contradiction
    unfold date at e
    unfold report duration check
    omega
  rintro ⟨d,j,e⟩
  refine ⟨1023+4096*j,?_,?_,?_⟩
  · unfold report duration check at e
    unfold date
    omega
  · rw [listen,if_pos (by omega)]
  rw [held,even,d]

theorem aligned (t : Nat) :
    let z := watch B G H
    Probe.detector.fires (Rule30.run z t) ↔
    ∃j,t=report j ∧ signal z (rim 42) B (check j)=true := by
  dsimp only
  rw [clock]
  have h (j : Nat) :
      signal (watch B G H) (rim 42) B (check j)=gate B G H true true := by
    rw [show check j=4*(3*j)+3 by unfold check;omega]
    exact (repeated B G H (same _ _ _ _ _ _ _) _).2
  constructor
  · rintro ⟨u,j,e⟩
    exact ⟨j,e,(h _).trans u⟩
  rintro ⟨j,e,p⟩
  exact ⟨(h _).symm.trans p,j,e⟩

theorem alarm :
    let z := watch B G H
    (∃t,Probe.detector.fires (Rule30.run z t)) ↔ ever z (rim 42) B := by
  dsimp only
  have h : ever (watch B G H) (rim 42) B ↔ gate B G H true true=true :=
    forecast B G H (same _ _ _ _ _ _ _)
  rw [h]
  constructor
  · rintro ⟨t,e⟩
    exact ((clock B G H _).mp e).1
  exact fun u=>⟨_,(clock B G H _).mpr ⟨u,0,rfl⟩⟩

theorem permanent (h : ¬ever (watch B G H) (rim 42) B) (t : Nat) :
    ¬Probe.detector.fires (Rule30.run (watch B G H) t) :=
  fun p=>h ((alarm B G H).mp ⟨t,p⟩)

theorem positive (h : ever (watch B G H) (rim 42) B) (j : Nat) :
    Probe.detector.fires (Rule30.run (watch B G H) (report j)) := by
  have e : gate B G H true true=true := (forecast B G H (same _ _ _ _ _ _ _)).mp h
  exact (clock B G H _).mpr ⟨e,j,rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork

import Rule30.DoubleRelayBobbinTrackSwitchbackDelay

/-! Self-timing. In the dual mode every pulse predicts the next
contact, even when no count, previous pulse or initial date is available.
The next pulse gap recovers that site's raw answer. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

def delay (b : Bool) : Nat := if b then 46099 else 89515

theorem cadence (b : Bool) : gap true b=delay b+40733 := by decide +revert

theorem dualWindow (a : Open .ring .ask x) (dense : Bool)
    {t : Nat} (u : t<132931) : mark dense x t ↔ t=delay (x 224) := by
  rw [window (both:=true) a dense u]
  cases x 224 <;> simp [result,delay]

theorem dual (a : Open .ring .ask x) (dense : Bool) (t : Nat) :
    mark dense x t ↔ ∃n,t=clock true x n+delay (run x (clock true x n) 224) := by
  rw [receive (both:=true) a]
  exact exists_congr (fun n=>by cases run x (clock true x n) 224 <;> simp [delay])

theorem advance (x : Row) (n : Nat) :
    clock true x (n+1)=clock true x n+delay (run x (clock true x n) 224)+40733 := by
  rw [clock,cadence,Nat.add_assoc]

/-- A single sighting synchronizes both the next sample and the complete
interval of possible subsequent alarms. The next gap cannot hide any
earlier pulse. -/
theorem sync (a : Open .ring .ask x) {dense : Bool} {t : Nat}
    (m : mark dense x t) :
    Open .ring .ask (run x (t+40733)) ∧
      ∀u,0<u → u≤130248 →
        (mark dense x (t+u) ↔ u=gap true (run x (t+40733) 224)) := by
  obtain ⟨n,e⟩ := (dual a dense t).mp m
  have q : t+40733=clock true x (n+1) := by rw [advance,e]
  have p : Open .ring .ask (run x (t+40733)) := by
    rw [q]; exact question (both:=true) a (n+1)
  refine ⟨p,?_⟩
  intro u l h
  by_cases s : 40733≤u
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le s
    rw [←Nat.add_assoc,mark,Beacon.Long.shift,←show mark dense (run x (t+40733)) v =
      test 17 dense (run x (t+40733)) v from rfl,
      dualWindow p dense (by omega),cadence]
    omega
  have z : u≠gap true (run x (t+40733) 224) := by
    have := bounds true (run x (t+40733) 224)
    omega
  refine iff_of_false ?_ z
  rw [e,Nat.add_assoc,mark,Beacon.Long.shift]
  have b := bounds true (run x (clock true x n) 224)
  rw [cadence] at b
  intro f
  have w := (dualWindow (question (both:=true) a n) dense
    (by omega : delay (run x (clock true x n) 224)+u<132931)).mp f
  omega

theorem selfTimed (a : Open .ring .ask x) {dense : Bool} {t : Nat}
    (m : mark dense x t) :
    let b := run x (t+40733) 224
    (∀j<224,run x (t+40733) j=x j) ∧
      (mark dense x (t+86832) ↔ b=true) ∧
      (mark dense x (t+130248) ↔ b=false) ∧
      (∀u,0<u → u<gap true b → ¬mark dense x (t+u)) := by
  obtain ⟨p,g⟩ := sync a m
  refine ⟨fun _ h=> shared p a h,?_,?_,fun u l h=>?_⟩
  · rw [g _ (by decide) (by decide)]; cases run x (t+40733) 224 <;> decide
  · rw [g _ (by decide) (by decide)]; cases run x (t+40733) 224 <;> decide
  have := bounds true (run x (t+40733) 224)
  rw [g _ l (by omega)]
  omega

/-- A hot edit changes the very next pulse time and therefore the
next exposed contact. The gate needs no repair after the edit. -/
theorem steer (a : Open .ring .ask x) (n : Nat) (dense : Bool) :
    let y := run x (clock true x n)
    Open .ring .ask (flip y) ∧
      gap true (flip y 224)≠gap true (y 224) ∧
      (mark dense (flip y) 46099 ↔ mark dense y 89515) ∧
      (mark dense (flip y) 89515 ↔ mark dense y 46099) ∧
      ∀k,Open .ring .ask (run (flip y) (clock true (flip y) k)) := by
  intro y
  have p : Open .ring .ask y := question (both:=true) a n
  have q : Open .ring .ask (flip y) := replace p (fun _ h=>if_neg (by omega))
  refine ⟨q,?_,?_,?_,question (both:=true) q⟩
  · rw [flip,if_pos rfl]; cases y 224 <;> decide
  · rw [dualWindow q dense (by decide),dualWindow p dense (by decide),flip,if_pos rfl]
    cases y 224 <;> decide
  rw [dualWindow q dense (by decide),dualWindow p dense (by decide),flip,if_pos rfl]
  cases y 224 <;> decide

end Rule30.TrackChime.Switchback

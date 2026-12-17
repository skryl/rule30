import Rule30.TrackLyricWestProbeSail

/-! Acceptance still occurs at completion. Only a live round
waits for the surviving half-speed pulse. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

variable {p : CTS.Program} {f : Nat → Pair} {b : Chain} {P w : Word}
  {N t T D k u d H : Nat}

theorem firstReply (a : enter p f b N T D) (z : 0<D)
    (e : ∀i,test (feed f T D) D i=true ↔ i=D+lag D) :
    ring p f b N (T+lag D) := by
  obtain ⟨l,m,v,g⟩ := a
  have q (i : Nat) (_ : 0<i) (a : i<D+lag D) : test (feed f T D) D i=false :=
    Bool.eq_false_iff.mpr (mt (e _).mp (Nat.ne_of_lt a))
  obtain ⟨r,y⟩ := atEvent g l z (by omega : 0<D+lag D) q (by intros;omega)
  rw [show T-D+(D+lag D)=T+lag D by omega] at r y
  exact ⟨by omega,r,by rw [y,response,if_pos ((e _).mpr rfl)]⟩

theorem lastReply (a : enter p f b N T D) (z : 0<D)
    (q : ∀i,test (feed f T D) D i=false)
    (m : 2*D<3*H) (h : H=top (record (feed f T D) (D-1)) (D-1)) :
    ∃y,process p f b N (T+3*H)=load (wait p H-3*H) y := by
  obtain ⟨l,c,v,g⟩ := a
  have r : D+lag D<D+3*H := by unfold lag;omega
  have s (i : Nat) (b : D+lag D<i) (e : i<D+3*H) :
      slow (feed f T D) D 0 i=false :=
    Bool.eq_false_iff.mpr (mt (selected (by omega) h (Nat.le_of_lt b)).mp (Nat.ne_of_lt e))
  have x : slow (feed f T D) D 0 (D+3*H)=true :=
    (selected (by omega) h (Nat.le_of_lt r)).mpr rfl
  obtain ⟨_,y⟩ := atEvent g l z (by omega : 0<D+3*H) (fun i _ _ => q i) s
  rw [show T-D+(D+3*H)=T+3*H by omega,response,q,if_neg (by decide),x,
    decide_eq_true r,Bool.true_and,if_pos rfl,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide : 0<3)] at y
  exact ⟨_,y⟩

theorem height (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let D := interval p w.length k
    let H := high (observed p w k t)
    2*D<3*H ∧ H<D := by
  let H := high (observed p w k t)
  let D := interval p w.length k
  obtain ⟨m,h⟩ := bits o i l
  change lead H=_ at m
  change 0<tail H at h
  unfold tail at h
  have y : 2*D<3*H := by unfold D interval;omega
  have q : H=top (record (feed (trace p w) (date p w k t) D) (D-1)) (D-1) :=
    recordAt _ _ (duration ..)
  exact ⟨y,(latest (duration ..) (by omega) q).1⟩

theorem room (o : opening (table P) w k t) (i : 0<k)
    (n : opening (table P) w (k+1) u)
    (e : date (table P) w k t+d=date (table P) w (k+1) u)
    (l : H<interval (table P) w.length k) :
    3*H<d ∧ fit (d-3*H) (depth (table P) w.length (k+1)) := by
  have a := ampleTime P w.length k
  have y := Sync.early o i
  have z := Sync.early n (Nat.succ_pos _)
  rw [date,date] at e
  rw [span _ _ (k+1),span] at a
  rw [span] at y z
  rw [span,span] at e
  unfold interval at l
  unfold fit
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry

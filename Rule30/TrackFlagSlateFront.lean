import Rule30.TrackFlagSlateLens

/-! On a successful first-row query the visible front
reaches this pair at exactly F. The next two pairs start with
the known high and the chosen raw packet bit. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e : Nat} {x : Row} {w : Word}

theorem covered (g : valid p e) :
    (∀t,date p e≤t → t<finish p e → view p x t=Duo.blank) ↔
      clear x (date p e) (ray e-1) (duration e) := by
  rw [←triangle]
  constructor
  · intro h j l
    have u : date p e+j<finish p e := by unfold finish;omega
    exact (quietAt (through g (by omega) (Nat.le_of_lt u)) _).mp (h _ (by omega) u)
  intro h t l u
  apply (quietAt (through g (by omega) (Nat.le_of_lt u)) _).mpr
  unfold finish at u
  simpa only [Nat.add_sub_of_le l] using h (t-date p e) (by omega)

theorem certify (g : valid p e)
    (h : ∀t,date p e≤t → t<finish p e → view p x t=Duo.blank)
    (low : (view p x (finish p e)).1=false) :
    clear x (date p e) (ray e) (duration e) := by
  let f := finish p e
  have a : path p f=ray e-1+↑f := through g (by unfold f finish;omega) (Nat.le_refl _)
  rw [atRay a] at low
  have u := (covered g).mp h
  intro i l z
  by_cases v : i=ray e-1+2*↑(duration e)
  · rw [v]
    apply Bool.eq_false_iff.mpr
    intro y
    exact Bool.false_ne_true (low.symm.trans (crest u y))
  exact u i (by omega) (by omega)

theorem emptyWide (g : valid p e) (h : wins w e) :
    ∀i,ray e-3≤i → i< -2 → frame ((Queue.code p).row w) (date p e) i=false := by
  intro i y u
  let q := panel p
  have k := TrackPairRead.Serial.deep q (exponent e)
  have a : q.source=(-2:Int) := rfl
  have l : q.tap (exponent e)<i := by
    unfold ray depth duration at y
    unfold exponent at k ⊢
    omega
  have v := q.periodic 0 (exponent e) 3 i l
  rw [Nat.zero_add,Nat.mul_comm _ 3] at v
  rw [snapshot,winning g h]
  apply v.trans
  rw [q.fromSeed 0,Nat.mul_zero,Nat.zero_add,frame]
  exact (q.e.start.after 1).2 _ (by change _<(0:Int)-_;omega)

theorem endPair
    (h : clear ((Queue.code p).row w) (date p e) (ray e) (duration e)) :
    frame ((Queue.code p).row w) (finish p e) (ray e)=true := crest h (marker p w e)

theorem arrived (g : valid p e) (h : wins w e) :
    (∀t,date p e≤t → t<finish p e → view p ((Queue.code p).row w) t=Duo.blank) ∧
    view p ((Queue.code p).row w) (finish p e)=Duo.tip ∧
    view p ((Queue.code p).row w) (finish p e+1)=Duo.peak := by
  have m := emptyWide g h
  let x := (Queue.code p).row w
  let f := finish p e
  have ready : clear x (date p e) (ray e) (duration e) := by
    intro i l u
    exact m i (by omega) (by unfold ray depth at u;omega)
  have a : frame x f (ray e)=true := endPair ready
  have b : frame x f (ray e-1)=false :=
    before (fun i l u => m i (by omega) (by unfold ray depth at u;omega))
  have c : frame x f (ray e-2)=false :=
    before (fun i l u => m i (by omega) (by unfold ray depth at u;omega))
  have y : path p f=ray e-1+↑f := through g (by unfold f finish;omega) (Nat.le_refl _)
  refine ⟨(covered g).mpr ?_,?_,?_⟩
  · intro i l u
    exact m i (by omega) (by unfold ray depth at u;omega)
  · change view p x f=Duo.tip
    rw [atRay y,Int.sub_add_cancel,b,a]
    rfl
  change view p x (f+1)=Duo.peak
  rw [atRay (endAt g),show ray e-2+1=ray e-1 by omega,update,update,
    show ray e-2+1=ray e-1 by omega,Int.sub_add_cancel,Int.sub_add_cancel,c,b,a]
  rfl

end Rule30.TrackFlag.Walk.Feed

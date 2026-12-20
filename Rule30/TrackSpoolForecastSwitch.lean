import Rule30.TrackSpoolForecastCompare
import Rule30.LampStopMaskPulse
import Rule30.DoubleRelayBobbinUniversalBinaryExact

/-!
In the equal-width check arrays, one generated X mark at exactly
the same absolute time and site reverses the entire subsequent
stationary alarm in a diagnostic copy. The original run is unedited.
The times are proved arithmetically, not replayed one tick at a time.
-/
namespace Rule30.TrackSpool.Forecast.Cases
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
open Herald (strip)
set_option Elab.async false
set_option maxHeartbeats 780000

theorem bits (b : Bool) : (tape b).length=17592186723893248 := by
  rw [size]
  have p : (alphabet.program control).length=3518437309546496 := Universal.binary_payload
  have e : alphabet.B=2097152 := Universal.binary_base
  rw [p,e]

theorem selected (b : Bool) : (strip (tape b)).length=524288020 := by
  have k : (tape b).length%2^(23+2)=2^23 := by rw [bits]
  have s : Herald.depth (tape b)=23 := Switch.Command.exactDepth k
  rw [strip,pick_length,s,bits]

theorem startAlarm (b : Bool) : date (tape b).length=1519965597201361077 := by
  rw [date,←Herald.count_eq,selected,Mask.date,Mask.width]
  have e : Track.Fixed.P.length=3518437309546496 := Universal.binary_payload
  rw [e]

theorem constantTick : Mask.tick Track.Fixed.P 162321=1519964917934454425 := by
  have e : Track.Fixed.P.length=3518437309546496 := Universal.binary_payload
  rw [Mask.tick,Mask.startAt,e]

theorem markerAt (b : Bool) :
    ∃a w : Word,strip (tape b)=a++b::w ∧ a.length=162321 ∧ w.length=524125698 := by
  let z := strip (tape b)
  have n : z.length=524288020 := selected b
  have h : 162321<z.length := by omega
  have e : z[162321]=b := by
    have g : z[162321]?=some true ↔ b=true := bit b
    rw [List.getElem?_eq_getElem h,Option.some.injEq] at g
    cases b <;> simp_all
  refine ⟨z.take 162321,z.drop (162321+1),?_,by rw [List.length_take,n];decide,by rw [List.length_drop,n]⟩
  have q := List.take_append_drop (162321+1) z
  rw [List.take_succ_eq_append_getElem h,e,List.append_assoc] at q
  exact q.symm

def T : Nat := 1519964917934454425
def site : Int := 345922961726
def D : Nat := 1519965597201361077
def changed (x : Row) := Shuttle.Switch.patch x T site

theorem raw (b : Bool) (t : Nat) :
    let x := board (tape b)
    run x T site=b ∧
    (∀i,changed x T i≠run x T i ↔ i=site) ∧
    (pulse.fires (run x t) ↔ D≤t ∧ (t-D)%17=0 ∧ b=true) ∧
    (pulse.fires (changed x t) ↔ D≤t ∧ (t-D)%17=0 ∧ b=false) := by
  obtain ⟨a,w,e,l,m⟩ := markerAt b
  have k : Mask.singleton a.length=key := by
    funext j; by_cases h : j=162321
    · subst j;rw [Mask.singleton,key,l]
    simp [Mask.singleton,key,l,h,Ne.symm h]
  have s : Mask.site w.length=site := by rw [m];rfl
  have z : Mask.tick Track.Fixed.P a.length=T := by rw [l,constantTick];rfl
  have d : Mask.date Track.Fixed.P (a++b::w).length=D := by
    rw [←e,Herald.count_eq];exact startAlarm b
  have h := Mask.critical Track.Fixed.P a w true b t
  have p := Mask.marker Track.Fixed.P a w key true b
  dsimp only at h p ⊢
  rw [Mask.altered,k,d,s,z,←e] at h
  rw [Mask.altered,z,s,←e] at p
  rw [p.1] at h
  exact ⟨p.1,p.2,h.2.1,by simpa [changed] using h.2.2⟩

end Rule30.TrackSpool.Forecast.Cases

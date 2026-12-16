import Rule30.CompassBellApertureSevenSoundPortRivetTallyOrbit

/-! Every tick counts, including the first 26. Both the
horizontal first loss and the vertical alarm use the original
time origin, also for the diagnostic histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally
open Meter.Thirteen (FirstAt)

structure Clock (y : Nat → Row) : Prop where
  early : ∀t<26,Lower (y t) 0 (8+t)
  contact : Reef.Ready (y 26)
  law : ∀t,y (26+t)=run (y 26) t

structure Ring (y : Nat → Row) (j : Nat) : Prop where
  before : ∀t<30+13*j,Reef.Rhythm (y t) t
  warning : Reef.warn (y (26+13*j))=true
  marker : Reef.gate (y (30+13*j))=true
  missed : y (30+13*j) 0=false
  horizontal : FirstAt (fun t=>Sound.alarmBit.fires (y t)) (30+13*j)
  vertical : FirstAt (Meter.Thirteen.alarm y) (49+13*j)
  empty : Meter.Thirteen.tape (y (49+13*j))=[]

def Rest (y : Nat → Row) := ∀t,Reef.Rhythm (y t) t ∧ ¬Meter.Thirteen.alarm y t
def Verdict (y : Nat → Row) (j : Nat) (g : Bool) := if g then Ring y j else Rest y

variable {y : Nat → Row} {t j : Nat} {g : Bool}

theorem rhythmShift {x : Row} (h : Reef.Rhythm x t) : Reef.Rhythm x (26+t) := by
  have e : (26+t)%13=t%13 := by omega
  exact ⟨by rw [e,h.enter],by rw [e,h.due],by rw [e,h.high],h.silent⟩

theorem Clock.dormant (h : Clock y) (l : t<30) : ¬Meter.Thirteen.alarm y t := by
  apply Reef.dormant
  intro i a
  by_cases v : i<26
  · exact h.early _ v 11
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=26+k := ⟨i-26,by omega⟩
  rw [h.law]
  have e := Reef.reach h.contact.lower h.contact.front
  have u : Lower (run (y 26) k) 0 (8+k) := by
    by_cases r : k<3
    · exact (e.1 k r).1
    rw [show k=3 by omega];exact e.2
  exact (u.phase (u:=8+(26+k)) (by omega)) 11

theorem Clock.shift (h : Clock y) (l : 4≤t) :
    Meter.Thirteen.alarm y (26+t) ↔ Meter.Thirteen.alarm (run (y 26)) t := by
  simp only [Meter.Thirteen.alarm,show 26+t-4=26+(t-4) by omega,
    show 26+t-3=26+(t-3) by omega,show 26+t-2=26+(t-2) by omega,
    show 26+t-1=26+(t-1) by omega,h.law,l,show 4≤26+t by omega]

theorem Clock.rest (h : Clock y) (p : Reef.Quiet (y 26)) : Rest y := by
  intro t
  constructor
  · by_cases a : t<26
    · exact Reef.shape (h.early t a)
    obtain ⟨k,rfl⟩ : ∃k : Nat,t=26+k := ⟨t-26,by omega⟩
    rw [h.law]
    exact rhythmShift ((h.contact.steady p).1 k).1
  by_cases b : t<30
  · exact h.dormant b
  obtain ⟨k,rfl⟩ : ∃k : Nat,t=26+k := ⟨t-26,by omega⟩
  rw [h.shift (by omega)]
  exact h.contact.quiet p _

theorem Clock.ring (h : Clock y) (p : Reef.Loss (y 26) j) : Ring y j := by
  have a : ∀t<30+13*j,Reef.Rhythm (y t) t := by
    intro i l
    by_cases b : i<26
    · exact Reef.shape (h.early _ b)
    obtain ⟨k,rfl⟩ : ∃k : Nat,i=26+k := ⟨i-26,by omega⟩
    rw [h.law]
    exact rhythmShift (p.before k (by omega))
  have e := h.contact.vertical p
  have c : 30+13*j=26+(13*j+4) := by omega
  have d : 49+13*j=26+(13*j+23) := by omega
  refine ⟨a,by rw [h.law];exact p.request,by rw [c,h.law];exact p.marker,
    by rw [c,h.law];exact p.low,⟨by dsimp only;rw [c,h.law];exact p.fires,fun i l=>(a i l).silent⟩,
    ⟨?_,?_⟩,by rw [d,h.law];exact e.2⟩
  · rw [d,h.shift (by omega)]
    exact e.1.1
  intro i l
  by_cases b : i<30
  · exact h.dormant b
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=26+k := ⟨i-26,by omega⟩
  rw [h.shift (by omega)]
  exact e.1.2 _ (by omega)

theorem Verdict.exact (h : Verdict y j g) :
    ((∃t,Sound.alarmBit.fires (y t)) ↔ g=true) ∧
      ((∃t,Meter.Thirteen.alarm y t) ↔ g=true) := by
  cases g with
  | true =>
    change Ring y j at h
    exact ⟨iff_of_true ⟨_,h.horizontal.1⟩ rfl,iff_of_true ⟨_,h.vertical.1⟩ rfl⟩
  | false =>
    change Rest y at h
    exact ⟨iff_of_false (fun ⟨_,a⟩=>(h _).1.silent a) Bool.false_ne_true,
      iff_of_false (fun ⟨_,a⟩=>(h _).2 a) Bool.false_ne_true⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet

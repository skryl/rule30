import Rule30.BobbinLogicTailBoundaryPulsePostArrival

/-! The stationary detector fires exactly when an input conjunction
is true. Finite data have two common periodic exteriors. Unbounded
streams may be arbitrary static data. The latter theorem by itself
does not give an effective program encoding. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request

variable {f : Data} {m j t : Nat}

theorem finiteHit (h : Found f j) (l : j<m) :
    (∀t,t<date j → ¬detector.fires (Rule30.run (finite f m) t)) ∧
    detector.fires (Rule30.run (finite f m) (alarmTime j)) :=
  transmit (j:=j) (funext (west f m)) (expose (found h l))

theorem finiteMiss (h : Unmatched f m) (t : Nat) :
    ¬detector.fires (Rule30.run (finite f m) t) :=
  protectedTick (k:=t+1) (funext (west f m)) (expose (clearTrace h (t+1))) (by omega)

theorem earliest (h : hit (f j)=true) : ∃i,i≤j ∧ Found f i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : Unmatched f j
    · exact ⟨j,Nat.le_refl _,e,h⟩
    unfold Unmatched at e
    simp only [Classical.not_forall] at e
    obtain ⟨r,l,e⟩ := e
    have v : hit (f r)=true := by
      cases p : hit (f r) with
      | false => exact False.elim (e p)
      | true => rfl
    obtain ⟨i,k,s⟩ := ih r l v
    exact ⟨i,by omega,s⟩

theorem bounded (f : Data) (m : Nat) :
    detector.eventually (finite f m) ↔ ∃j,j<m ∧ hit (f j)=true := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro e
    apply finiteMiss (m:=m) (f:=f) _ t h
    intro j l
    cases p : hit (f j) with
    | false => rfl
    | true => exact False.elim (e ⟨j,l,p⟩)
  rintro ⟨j,l,h⟩
  obtain ⟨i,li,g⟩ := earliest h
  exact ⟨_,(finiteHit g (show i<m by omega)).2⟩

theorem localAlarm (f : Data) {t m : Nat} (l : t≤m) :
    detector.fires (Rule30.run (rack f) t) ↔
    detector.fires (Rule30.run (finite f m) t) := by
  rw [decoded,decoded]
  have q (i : Nat) (u : i<25) : Rule30.run (finite f m) t (-795+(i:Int))=
      Rule30.run (rack f) t (-795+(i:Int)) :=
    light_cone (fun j _ r => common f m j (by omega))
  exact ⟨fun g i u => (q i u).trans (g i u),fun g i u => (q i u).symm.trans (g i u)⟩

theorem streamHit (h : Found f j) :
    (∀t,t<date j → ¬detector.fires (Rule30.run (rack f) t)) ∧
    detector.fires (Rule30.run (rack f) (alarmTime j)) := by
  have a := finiteHit (m:=alarmTime j+1+j) h (by omega)
  refine ⟨fun t l q => a.1 t l ((localAlarm f ?_).mp q),(localAlarm f ?_).mpr a.2⟩
  · unfold alarmTime;omega
  omega

theorem streamMiss (h : ∀j,hit (f j)=false) (t : Nat) :
    ¬detector.fires (Rule30.run (rack f) t) :=
  fun q => finiteMiss (f:=f) (m:=t) (fun i _ => h i) t ((localAlarm f (Nat.le_refl t)).mp q)

theorem unbounded (f : Data) :
    detector.eventually (rack f) ↔ ∃j,hit (f j)=true := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro e
    apply streamMiss (f:=f) _ t h
    intro i
    cases p : hit (f i) with
    | false => rfl
    | true => exact False.elim (e ⟨i,p⟩)
  rintro ⟨j,p⟩
  obtain ⟨i,_,u⟩ := earliest p
  exact ⟨_,(streamHit u).2⟩

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post

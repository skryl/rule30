import Rule30.TrackPairReadControlStream

/-! A bounded-gap, single-raw-bit criterion for the translated Queue.
The control result proves the same equivalence on Rule 240. -/
namespace Rule30.TrackPairRead.Control
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 2300000

def beat (p : CTS.Program) (h : Word) := stride p*2^(first p h)

theorem progression (p : CTS.Program) (w h : Word) (k : Nat) :
    seen p w (beat p h*(2*k+1))=true ↔ trial p ((Queue.code p).row w) h := by
  have b := Four.enough p
  rw [event,beat,Nat.mul_assoc,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by omega : 0<stride p),
    value,agrees,choose]
  simp [starts p h]

theorem sound (p : CTS.Program) (w : Word) (t : Nat) (a : seen p w t=true) :
    Halts CTS.next CTS.halted (CTS.initial p w) :=
  (result p w).mp ⟨_,((agrees ..).mp ((event ..).mp a).2).2⟩

theorem periodic (p : CTS.Program) (w : Word) :
    (∃d : Nat,0<d ∧ ∀k : Nat,seen p w (d*(2*k+1))=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨d,_,a⟩
    exact sound p w _ (a 0)
  intro g
  obtain ⟨h,a⟩ := (result p w).mpr g
  have b := Four.enough p
  exact ⟨beat p h,Nat.mul_pos (by omega) (Nat.two_pow_pos _),
    fun k => (progression p w h k).mpr a⟩

theorem gaps (p : CTS.Program) (w : Word) :
    (∃L : Nat,∀cut : Nat,∃t,cut<t ∧ t≤cut+L ∧ seen p w t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨t,_,_,g⟩ := a 0
    exact sound p w t g
  intro g
  obtain ⟨d,a,f⟩ := (periodic p w).mpr g
  refine ⟨2*d,fun cut => ?_⟩
  let k := (cut+d)/(2*d)
  have b : 2*d*k≤cut+d := Nat.mul_div_le ..
  have c : cut+d<(k+1)*(2*d) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<2*d)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm,Nat.mul_succ] at c
  have u : d*(2*k+1)=2*d*k+d := by rw [Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm d]
  exact ⟨_,by rw [u];omega,by rw [u];omega,f k⟩

theorem late (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ seen p w t=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,g⟩;exact sound p w t g
  intro g
  obtain ⟨_,a⟩ := (gaps p w).mpr g
  obtain ⟨t,h,_,f⟩ := a cut
  exact ⟨t,h,f⟩

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (code Fixed.source).row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ run x t (path Fixed.source t)=true) ↔
      Two.CM.Terminates p c :=
  (late Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let w := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p c)
    let x := (code Twin.Fixed.program).row w
    (∃t,cut<t ∧ run x t (path Twin.Fixed.program t)=true) ↔ Two.CM.Terminates p c :=
  (late Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem shiftOnly (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (code Fixed.source).row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ drift x t (path Fixed.source t)=true) ↔ Two.CM.Terminates p c := by
  simp only [←same]
  exact cm2 p c cut

end Rule30.TrackPairRead.Control

import Rule30.CompassQueueFlareResendTrainQuiet
import Rule30.CouplerFlareCatch

/-! Follow the FlareMark source through the first generated pop
and its successive trains. The remaining three raw taps read 010
while the Binary queue state reads 110. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
open Rule30.Coupler.FlareMark (sender top moves pins reading)
open Tower.Sentry.Canal.Refrain (program current)
set_option Elab.async false

abbrev board := Rule30.Coupler.FlareMark.board
abbrev fuel := Rule30.Coupler.FlareMark.bits

variable (n : Nat)

def launch (k : Nat) := Binary.elapsed program [true] k

theorem train (k : Nat) :
    let c := sender n true
    Binary.parse c 4 (c.row (launch (1+4*k))) (1+4*k)
      (List.replicate (k+1) Siren.flag).flatten=true := by
  have h := (moves n (1+4*k)).2.1
  rw [(Tower.Sentry.Canal.Refrain.aligned k).1,Tower.Sentry.Canal.Refrain.ready,
    Siren.rawTrain] at h
  exact h

theorem dates : launch 1=85 ∧ launch 2=91 ∧ launch 3=1439 := by decide +kernel

theorem second :
    (current true 2).tape=[true,true,false] ∧
    Binary.parse (sender n true) 4 ((sender n true).row 91) 2 [true,true,false]=true ∧
    (∀ d,Binary.Move (sender n true) [4] ((sender n true).row 85) d ↔ d=6) := by
  obtain ⟨_,_,t,_,e,l,_⟩ := moves n 1
  change 85+t=91 at l
  rw [show t=6 by omega] at e
  exact ⟨rfl,(moves n 2).2.1,e⟩

def tapsAt (n t : Nat) := [19,18,16,13].map fun j =>
  run (board n true) t (site n+↑(j+t:Nat))

theorem real (t : Nat) : tapsAt n t=pins n t := by
  obtain ⟨a,b,c,d⟩ := Rule30.Coupler.FlareMark.taps n
  simp only [tapsAt,pins,List.map_cons,List.map_nil,a,b,c,d,
    Int.natCast_add,←Int.add_assoc]
  rfl

theorem literal : tapsAt n 170=Siren.flag ∧ (tapsAt n 182).tail=[false,true,false] := by
  refine ⟨(real n 170).trans (Rule30.Coupler.FlareMark.written n).2,?_⟩
  simp only [tapsAt,List.map_cons,List.map_nil,Int.natCast_add,←Int.add_assoc,reading]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald

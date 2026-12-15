import Rule30.TwoFeedbackFiveSerial

/-!
Terminate a finite prefix on the same stationary alarm as the dense
compiler. The displacement, the complete constant part of the board
and the signed-literal wiring are fixed by length and initial state.
-/
namespace Rule30.Two.Feedback.Five.Serial
open Dwell

def span (n : Nat) := turns (position n)+delay (position n)

def final (f : Input) (n : Nat) (s : State) := board (program f n) s

def address (n k : Nat) : Int := 6*↑(span n)+site (position k)

def localSite (n : Nat) (i : Int) := i-6*↑(span n)

def source (n : Nat) (i : Int) := index (localSite n i)

def enable (n : Nat) (i : Int) :=
  let j := localSite n i
  decide (-57*↑(position n)≤j ∧ j<0) && mask j

theorem bounded {n : Nat} {i : Int} (h : enable n i=true) : source n i<n := by
  simp only [enable,Bool.and_eq_true,decide_eq_true_eq] at h
  have q := (located h.1.2).2
  unfold source
  by_cases e : n≤index (localSite n i)
  · have g := monotone e;omega
  omega

theorem pulse (f : Input) (n : Nat) (s : State) (t : Nat) :
    detector.fires (run (final f n s) t) ↔
      t=date (position n) ∧ eval (words f n) s=0 := by
  rw [final,Five.pulse,length,semantic]

private theorem form (f : Input) (n : Nat) (s : State) (i : Int) :
    final f n s i=
      if localSite n i<0 then
        load (program f n) (Seal.tape (Recurrent.Line.clock (delay (position n)) Wall.stripe))
          (localSite n i)
      else if localSite n i<8 then (packet s).testBit (localSite n i).toNat else false := by
  rw [final,board,placed,Wall.place,length,Five.seed]
  rfl

theorem projected (f : Input) (n : Nat) (s : State) (i : Int) :
    final f n s i=(final (fun _ => false) n s i ^^ (enable n i && f (source n i))) := by
  rw [form,form]
  unfold enable source
  by_cases h : localSite n i<0
  · rw [if_pos h,if_pos h]
    by_cases l : -57*↑(position n)≤localSite n i
    · have u : -↑(57*position n:Nat)≤localSite n i := by omega
      rw [← initial f n _ _ u h,← initial _ n _ _ u h]
      simp [tape,h,l]
    rw [earlier _ _ _ _ (by omega),earlier _ _ _ _ (by omega)]
    simp [l]
  simp [h]

theorem direct (f : Input) (n : Nat) (s : State) {k : Nat} (h : k<n) :
    final f n s (address n k)=f k := by
  have e : localSite n (address n k)=site (position k) := by
    unfold localSite address
    omega
  rw [form,e,if_pos (by unfold site;omega),inside _ h (here k),raw]

end Rule30.Two.Feedback.Five.Serial

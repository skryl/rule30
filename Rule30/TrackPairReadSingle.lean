import Rule30.TrackPairReadShiftReplay

/-! One raw bit at every tick on a nonadaptive path. The opening
and closing words must each include a pause in physical space.
Three different offsets for each history cover every alignment. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (ticket ticketLe retained plan date valid wins edge epoch within growth spacious period)
open TrackFlag.Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2100000

def phase (p : CTS.Program) (e : Nat) :=
  TrackFlag.Walk.focus e (((Serial.label (panel p) (ticket (panel p) e)).length-(plan p e).length)%3)
def span (p : CTS.Program) (e : Nat) := 6*(e+1)+2*phase p e
def depth (p : CTS.Program) (e : Nat) := 2*span p e
def ray (p : CTS.Program) (e : Nat) : Int := -2-↑(depth p e)
def finish (p : CTS.Program) (e : Nat) := date p e+span p e
def jump (p : CTS.Program) (e : Nat) := depth p (e+1)-depth p e

theorem small (p : CTS.Program) (e : Nat) : phase p e<3 := by
  unfold phase TrackFlag.Walk.focus TrackFlag.Walk.spare
  split <;> omega

theorem distance (p : CTS.Program) (e : Nat) :
    4≤jump p e ∧ jump p e≤20 ∧ depth p e+jump p e=depth p (e+1) := by
  have := small p e
  have := small p (e+1)
  unfold jump depth span
  omega

theorem room (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧
      finish p e+depth p (e+1)+TrackFlag.Glide.Raw.gap p+100<edge p (e+1) := by
  have := period p e
  have := spacious p e
  have := TrackFlag.Glide.Raw.margin p
  have := small p e
  have := small p (e+1)
  have g : P p≤edge p e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [growth,finish,depth,span,span]
  omega

theorem big {p : CTS.Program} {e : Nat} (g : valid p e) : 32≤e := by
  have a := (Serial.room (panel p) (Serial.label (panel p) (ticket (panel p) e))).2.2
  rw [←g.1] at a
  have := ticketLe (panel p) e
  have b := Nat.le_mul_of_pos_right (Serial.scale (panel p))
    (show 0<height (Serial.label (panel p) (ticket (panel p) e)).length from Nat.two_pow_pos _)
  have d : 0<(panel p).P := pos p
  unfold Serial.width at a
  unfold Serial.scale at a b
  omega

theorem later (p : CTS.Program) (h : Word) (cut i : Nat)
    (l : (written p h).length≤h.length) (u : i<3) :
    ∃e,cut<date p e ∧ valid p e ∧ plan p e=h ∧ phase p e=i := by
  let k := 3*cut+i+2
  let z := List.replicate k false++true::h
  let e := Serial.base (panel p) z
  have r : ticket (panel p) e=e := retained _ _
  have y : Serial.label (panel p) e=z := Serial.valid (Serial.room (panel p) z).1
  have b : plan p e=h := by rw [plan,r,y];exact Serial.returns _ _
  have a := (Serial.room (panel p) z).2.2
  have f : height z.length≤Serial.width (panel p) z.length :=
    Nat.le_mul_of_pos_left _ (by unfold Serial.scale;omega)
  have m : cut<height z.length := Nat.lt_of_le_of_lt
    (show cut≤3*z.length by simp [z,k];omega) Nat.lt_two_pow_self
  refine ⟨e,?_,⟨by rw [r,y],by rwa [b]⟩,b,?_⟩
  · change _≤e at a
    have := room p e
    have := spacious p e
    omega
  have n : ¬TrackFlag.Walk.spare e := TrackFlag.Walk.reserved _ _
  rw [phase,TrackFlag.Walk.focus,if_neg n,r,y,b]
  simp only [z,k,List.length_append,List.length_replicate,List.length_cons]
  omega

end Rule30.TrackPairRead.Single

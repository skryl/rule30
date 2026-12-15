import Rule30.ForwardLoomBlinkTrace

/-! A one-step inlet. The reference below is used solely to select
a strobe length and an uncorrected instruction of Balance. The real
Queue clock enters through the upper argument to Station.stage. -/
namespace Rule30.ForwardLoom.Blink
open Balance (Station)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Weave (score)
open Scale (detector)
open Ruler (frame)

private def tail : Row := fun i =>
  if i< -4 then bit (47+(i+4)) else decide (i= -1)

private theorem wall : Base tail (-4) 47 := by
  intro i h
  rw [tail,if_pos h]
  congr 1

private def unit : Clock where
  x := tail
  d := 0
  P := 1
  E := 0
  H := by
    intro i l
    simp [frame,run,step,localRule,tail,show ¬ i< -4 by omega,show ¬ i= -1 by omega,
      show ¬ i+1< -4 by omega,show ¬ i+1= -1 by omega,show ¬ i+1+1< -4 by omega,
      show ¬ i+1+1= -1 by omega]
  B k := (0-inspect (-4) (2^k)).toNat
  L k := by
    have := interior (-4) (2^k)
    rw [Nat.one_mul,show 0-↑(0-inspect (-4) (2^k)).toNat=inspect (-4) (2^k) by omega]
    exact wall.changed _

private theorem positive : Focus.sense unit 0=true := by
  have a : unit.tap 1= -4 := by
    apply Rightmost.unique (unit.change 1)
    constructor
    · change frame tail 2 (-4)≠tail (-4)
      decide
    intro i h
    by_cases u : 0≤i
    · exact unit.fixed _ i u
    change frame tail 2 i=tail i
    obtain e|e|e : i= -3 ∨ i= -2 ∨ i= -1 := by omega
    all_goals subst i;decide
  rw [Focus.sense,a]
  decide

def stage (t : Nat) : Station where
  work := [some false]
  limit := 0
  ref := unit
  address := 0
  age := t+1
  reserve := t+1
  fits := by change 1*(t+1)≤t+1;omega

theorem date (t : Nat) : (stage t).ticks=t+1 := Nat.one_mul _

theorem tape (t : Nat) : (stage t).tape=Escort.guard (t+1) [some false] := by
  change Escort.guard (t+1) (Escort.adjust (Focus.sense unit 0) [some false])=_
  rw [positive];rfl

theorem scoreAt (t : Nat) (b : Bool) :
    score (stage t).tape b=(stage t).threshold+(!b).toNat := by
  rw [tape,(Escort.balance ..).1]
  change _=0+(t+1)+_
  rw [Nat.zero_add]
  cases b <;> rfl

def finish (t : Nat) := Scale.stop (stage t).tape (stage t).threshold+1224

theorem late {x : Row} {t : Nat} (h : Balance.Setup x (stage t).tape (stage t).threshold)
    (u : Nat) :
    detector.fires (run x u) ↔ u=finish t ∧ x (stage t).point=false := by
  rw [h.late (s:=x (stage t).point) rfl (by rw [scoreAt];omega),scoreAt]
  unfold finish
  cases x (stage t).point <;> simp

end Rule30.ForwardLoom.Blink

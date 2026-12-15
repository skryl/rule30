import Rule30.CompassBellCrestTempoFieldCarryPhasePace

/-! At the second launch a seven-cell interval contains the source
phase, head and command class. Toggle the high endpoint. It edits the
decoded phase and the physical carry emitted 565 or 567 ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pace (roll)

def job (q b : Bool) := if q then last else toggle b
def glyph (z : Nat → Bool) :=
  let b := z 4 || !(z 3)
  let q := (!(z 0) && !(z 3)) || z 1
  (q,z 6 ^^ b,b)
def sense (x : Row) (j : Int) := glyph fun k => x (j-1100+↑k)
def alter (x : Row) (z : Int) (a e : Bool) := Duo.mark (run x (delay a)) (z+88) e
def packet (q a b e : Bool) :=
  let c := job q b
  Carry.toggle (front c.op a c.fresh false) (26-delay a) e
def join (q a b e : Bool) := roll (packet q a b e) (8-delay a)
def endState (q a b e : Bool) := Duo.series 70 (join q a b e)
def Correct (q a b e : Bool) :=
  glyph (fun k => (packet q a b e).testBit (20+k-delay a)) =
    (q,a^^e,(job q b).fresh) ∧ (endState q a b e).testBit 0=false ∧
    (endState q a b e).testBit 1=(job q b).output (a^^e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem works (q a b e : Bool) : Correct q a b e := by
  cases q <;> cases a <;> cases b <;> cases e <;> unfold Correct <;> decide +kernel

variable {x y : Row} {z : Int} {q a b e : Bool}
def StageAt (x : Row) (z : Int) (y : Row) (q a b : Bool) :=
  Stage x z y 71 (strip (job q b).op a (job q b).fresh)

theorem StageAt.altered (s : StageAt x z y q a b) (e : Bool) :
    Strip (alter x z a e) (z+62+↑(delay a)) (508-2*delay a) (packet q a b e) := by
  have d := date a
  have h := Carry.altered (i:=26-delay a) (Stage.front s false) e
  rw [show z+62+↑(delay a)+↑(26-delay a : Nat)=z+88 by omega] at h
  exact h

theorem StageAt.read (s : StageAt x z y q a b) (e : Bool) :
    sense (alter x z a e) (z+1182)=(q,a^^e,(job q b).fresh) := by
  have h (k : Nat) (hk : k≤6) :
      alter x z a e (z+1182-1100+↑k)=(packet q a b e).testBit (20+k-delay a) := by
    have d := date a
    rw [show z+1182-1100+↑k=z+62+↑(delay a)+↑(20+k-delay a : Nat) by omega]
    exact s.altered e _ (by omega)
  refine Eq.trans ?_ (works q a b e).1
  simp only [sense,glyph,h 0 (by decide),h 1 (by decide),h 3 (by decide),
    h 4 (by decide),h 6 (by decide)]

theorem StageAt.rejoined (s : StageAt x z y q a b) (e : Bool) :
    Stage (run (alter x z a e) (8-delay a)) z y 70 (join q a b e) := by
  have d := date a
  constructor
  · intro i hi
    rw [←(Stage.next s).1 i hi,show 8=delay a+(8-delay a) by omega,
      Nat.add_sub_cancel_left,run_add]
    cases e
    · rfl
    apply light_cone
    intro w _ l
    rw [alter,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
      if_neg (by omega)]
  have h := Duo.rolled (s.altered e) (8-delay a)
  rw [show z+62+↑(delay a)+↑(8-delay a)=z+↑(70:Nat) by omega,
    show 508-2*delay a-2*(8-delay a)=Duo.width 70 by unfold Duo.width;omega] at h
  exact h

theorem StageAt.finish (s : StageAt x z y q a b) (e : Bool) :
    let u := run (alter x z a e) (568-delay a)
    Rule30.HiddenTile.Pine.Below u z y ∧ u z=false ∧ u (z+1)=(job q b).output (a^^e) := by
  have h := Stage.after (k:=0) 70 (s.rejoined e)
  have d := date a
  rw [←run_add,show 8-delay a+8*70=568-delay a by omega] at h
  obtain ⟨_,l,m⟩ := works q a b e
  obtain ⟨v,w⟩ := h
  rw [BaseAt,Int.natCast_zero,Int.add_zero,wire] at v
  rw [Int.natCast_zero,Int.add_zero] at w
  have r := w 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  exact ⟨v,r.trans l,(w 1 (by decide)).trans m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase

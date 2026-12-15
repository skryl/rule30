import Rule30.CompassBellCrestTempoFieldCarryHeadsRead

/-! A single toggle at either input of the first reading changes
the physical output. The designated positions are the class bit and
the raw Queue head bit. These are separate single-change runs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity Touch job)
open Rule30.HiddenTile.Pine (Below)

def tap (j : Int) (g : Bool) := if g then j-1103 else j-1063
def bitIndex (g : Bool) := if g then 8 else 48
def rewrite (x : Row) (t : Nat) (j : Int) (g e : Bool) :=
  Duo.mark (run x t) (tap j g) e
def replay (x : Row) (t : Nat) (j : Int) (g e : Bool) (i : Nat) :=
  if i<t then run x i 2 else run (rewrite x t j g e) (i-t) 2
def output (q a b g e : Bool) :=
  let c := job q b
  Duo.series 71 (toggle (strip c.op a c.fresh) (bitIndex g) e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem verified (q a b g e : Bool) : (output q a b g e).testBit 0=false ∧
    (output q a b g e).testBit 1=(job q b).output (a^^e) := by
  cases q <;> cases a <;> cases b <;> cases g <;> cases e <;> decide +kernel

variable {x y : Row} {n t : Nat} {j : Int} {v : List Card} {q a b : Bool}

theorem reading (h : Touch x n t j v q a b) (g e : Bool) :
    let z := rewrite x (t-delay a) j g e
    firstRead z j=(atPhase (q^^(g&&e)) (a^^(!g&&e)),some (a^^(!g&&e))) := by
  have r := cells h
  dsimp only at r
  dsimp only [firstRead,rewrite,Duo.mark,tap]
  cases g <;> cases e <;>
    simp [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,r.1,r.2.2.2,
      show j-1103≠j-1063 by omega,show j-1063≠j-1103 by omega]

theorem replayStage (s : Phase.StageAt x (j-1182) y q a b) (g e : Bool) :
    let c := job q b
    let z := Duo.mark x (tap j g) e
    Stage z (j-1182) y 71 (toggle (strip c.op a c.fresh) (bitIndex g) e) := by
  have l : j-1182+↑(71:Nat)+↑(bitIndex g)=tap j g := by
    cases g <;> simp [bitIndex,tap] <;> omega
  constructor
  · intro i hi
    cases e
    · exact s.1 i hi
    rw [Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
      if_neg (by omega)]
    exact s.1 i hi
  have h := altered (i:=bitIndex g) s.2 e
  rwa [l] at h

theorem advance (h : Touch x n t j v q a b) (g e : Bool) :
    Ready (run (rewrite x (t-delay a) j g e) 568) n v ((job q b).output (a^^e)) := by
  obtain ⟨l,p,rfl,_,r⟩ := h
  have s : Phase.StageAt (run (run x p) 1100) (j-1182) (build n v) q a b := by
    rw [l]
    exact (installed r).stage
  have z := Stage.after (k:=0) 71 (replayStage s g e)
  obtain ⟨u,w⟩ := verified q a b g e
  obtain ⟨f,d⟩ := z
  rw [BaseAt,Int.natCast_zero,Int.add_zero,wire] at f
  rw [Int.natCast_zero,Int.add_zero] at d
  have low := d 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at low
  have hi := d 1 (by decide)
  have m : j-1181=slot n v := by rw [l,prior]
  rw [show j-1182+↑(1:Nat)=slot n v by omega] at hi
  rw [rewrite,Nat.add_sub_cancel,run_add]
  refine ⟨hi.trans w,fun i h => ?_⟩
  by_cases b : i<j-1182
  · exact f i b
  rw [show i=slot n v-1 by omega,shielded,←m,show j-1181-1=j-1182 by omega]
  exact low.trans u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads

import Rule30.LampStopCarrier29RimSite
import Rule30.LampStopCarrier29RimAdjustRun

/-! The first signal of a general 58-clock wave. Its first raw bit and its
position are both intrinsic. No earlier signal at any offset can occur. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust
open Output (shift translation)

variable {x : Row} {n p t j d T m : Nat} {b : Bool}

structure Sighting (x : Row) (t d : Nat) (b : Bool) : Prop where
  location : ∀i : Nat,signal (run x t) i ↔ i=d
  pin : run x t (-↑d)=b
  clear : ∀s<t,∀i : Nat,¬signal (run x s) i

theorem timeTag (a : Stock (frame x t) (n+293*block t d) (p+9*block t d+t)) :
    stamp (run (shift x n) t) d ↔
      t+d+2=293*block t d ∧ (p+9*block t d+t)%58=0 := by
  let q := block t d
  let r := t+d+295-293*q
  have l : 1≤r := by unfold r q block;omega
  have u : r≤293 := by unfold r q block;omega
  have eq (i : Nat) (h : i<14) :
      run (shift x n) t (-↑d-294-↑i)=(pair (p+9*q+t)).testBit (r+i) := by
    rw [translation,←pair_bit a _ (by omega),Ruler.frame]
    congr 1
    unfold r q block
    omega
  rw [←show r=293 ↔ t+d+2=293*block t d by unfold r q block;omega,←unique _ _ l u]
  exact ⟨fun f i h => (eq i h).symm.trans (f i h),fun f i h => (eq i h).trans (f i h)⟩

theorem localRead (e : t+d+2=293*j) :
    seen (run (shift x n) t) d=trit x (n+293*j) t := by
  rw [seen,translation,translation,Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame]
  rw [show (1-↑d-↑n-1:Int)=2-↑(n+293*j:Nat)+↑t by omega,
      show (-↑d-↑n-1:Int)=1-↑(n+293*j:Nat)+↑t by omega]

theorem quiet (a : Stock x n p) (h : Wave x n p T b) (l : t<T+223*block t d) :
    ¬signal (run (shift x n) t) d := by
  rintro ⟨s,u⟩
  have f := h (block t d)
  have e := (a.drop (block t d)).until (t:=t) (fun _ g => f.prior _ (by omega))
  obtain ⟨z,q⟩ := (timeTag e).mp s
  rw [localRead z,f.prior _ l,mode_congr (p:=0) q] at u
  exact u rfl

theorem first (a : Stock x n p) (h : Wave x n p T b) (l : d<70) (e : T+d+2=70*j) :
    Sighting (shift x n) (T+223*j) d (!(b ^^ odd j)) := by
  have f := h j
  have k : block (T+223*j) d=j := by unfold block;omega
  have z : Stock (frame x (T+223*j)) (n+293*block (T+223*j) d)
      (p+9*block (T+223*j) d+(T+223*j)) := by
    rw [k]
    exact (a.drop j).until f.prior
  constructor
  · intro i
    constructor
    · intro r
      have v : block (T+223*j) i=j := by
        apply Classical.byContradiction
        intro u
        exact quiet a h (by unfold block at *;omega) r
      have w := (timeTag (d:=i) (show Stock (frame x (T+223*j))
          (n+293*block (T+223*j) i) (p+9*block (T+223*j) i+(T+223*j)) by
        rw [v];rw [k] at z;exact z)).mp r.1
      omega
    · rintro rfl
      refine ⟨(timeTag z).mpr (by rw [k];exact ⟨by omega,f.aligned⟩),?_⟩
      rw [localRead (j:=j) (by omega)]
      have q := f.raw.2
      rw [mode_congr (p:=0) f.aligned] at q
      exact q
  · have g := f.raw.1
    rw [Ruler.frame] at g
    rw [translation,←g]
    congr 1
    omega
  intro s c i
  exact quiet a h (by unfold block;omega)

theorem moved (a : Stock (frame x T) n 1)
    (h : Wave (frame x T) n 1 (57+t) b) (l : Back.guard (T+57)<m) :
    Stock x (n+293*m) (Back.undo (T+57)+9*m) ∧
    Wave x (n+293*m) (Back.undo (T+57)+9*m) (T+57+t+223*m) (b ^^ odd m) := by
  apply Back.receive _ l
  · rw [Ruler.add]
    intro j
    have g := h j
    have f := g.aligned
    refine ⟨by omega,?_,?_⟩
    · intro i r
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
      exact (g.prior _ (by omega)).trans (mode_congr (by omega))
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,←Nat.add_assoc]
    exact g.observed
  rw [Ruler.add]
  have g : Stock (frame (frame x T) 57) n (1+57) := by
    apply a.until
    intro i r
    simpa only [Nat.mul_zero,Nat.add_zero] using (h 0).prior i (by omega)
  intro j i v
  rw [g j i v,Plate.word,Plate.word,show (1+57+9*j)%58=(0+9*j)%58 by omega]

end Adjust
end Rule30.LampStop.Carrier29.Rim

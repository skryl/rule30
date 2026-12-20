import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadFixed
import Rule30.Locality

/-!
A finite run of n arbitrary gates needs a 132n+16 cell patch on
the blank background. No continuation pulses enter the needed cone.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
set_option maxRecDepth 6200
set_option maxHeartbeats 2700000

def finite (s : Program) (r : Reg) : Row := fun i=>
  if -(132*(s.length:Int))<i then plant (controls s (fun _=>zero)) r i else false

variable {s : Program} {r : Reg} {p : Stream} {i : Int}

theorem samePrefix (e : -(132*(s.length:Int))<i) :
    finite s r i=plant (controls s p) r i := by
  rw [finite,if_pos e,plant,plant]
  by_cases d : i≤0
  · rw [if_pos d,if_pos d]
    have f : Same 0 (fun _=>zero) p := by intro k z;omega
    have a := ((shape s).seed f).lower (k:=(-i).toNat/2) (m:=1) (by omega)
    unfold tape
    dsimp only
    rw [a 0 (by omega)]
  rw [if_neg d,if_neg d]

theorem finiteRun (s : Program) (r : Reg) : Shows (finite s r) 0 0 s r := by
  let p := controls s (fun _=>zero)
  have g := (initial p r).shows (s:=s)
  intro u v e
  have l : u.length≤s.length := by rw [e,List.length_append];omega
  have h (j : Int) (d : 1≤j) : ray (finite s r) (0+84*u.length) (0+36*↑u.length+j)=
      ray (plant p r) (0+84*u.length) (0+36*↑u.length+j) :=
    light_cone (fun k z _=>samePrefix (by omega))
  rw [read,h 8 (by decide),h 16 (by decide)]
  exact g u v e

theorem bounded (s : Program) (r : Reg) :
    Pulse.Blank (finite s r) 16 ∧
    (∀i,i≤ -(132*(s.length:Int)) → finite s r i=false) ∧
    (∀v i,i≠8 → i≠10 → i≠16 → finite s r i=finite s v i) := by
  refine ⟨?_,fun i a=>if_neg (by omega),?_⟩
  · intro i a
    rw [finite,if_pos (by omega)]
    exact (literal _ _).2.2.2.2 i a
  intro v i a b c
  simp [finite,plant,a,b,c]

theorem answer (s : Program) (r : Reg) :
    let x := finite s r
    let i := -(48*(s.length:Int))
    let z := runGates s r
    Rule30.run x (84*s.length) (i+8)=z.lo ∧
    Rule30.run x (84*s.length) (i+16)=z.hi := by
  have g := finiteRun s r s [] (by simp)
  rw [read,ray,ray,Int.zero_add,Nat.zero_add,
    show 36*↑s.length+8-↑(84*s.length:Nat)= -(48*(s.length:Int))+8 by omega,
    show 36*↑s.length+16-↑(84*s.length:Nat)= -(48*(s.length:Int))+16 by omega] at g
  exact ⟨congrArg Reg.lo g,congrArg Reg.hi g⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad

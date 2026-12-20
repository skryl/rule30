import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteMixedRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every test or gate has one physical output. A diagnostic assignment there, made after any legal prefix, sends the chosen value through the common receiver and every legal continuation.
-/

namespace Field.Write.Mixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit.Quad.Pulse (writeC)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch (op)

variable {x y s : Tape} {n i j k q t r : Nat} {b c d sub : Bool}

def Op.contact : Op → Option (Nat × Nat)
  | .unit .. => none
  | .short .. => some (6,2)
  | .table .. => some (16,14)
  | .gate .. => some (66,95)

def assign (x : Tape) (t n : Nat) (b : Bool) := RingScan.replace (steps x t) n b

theorem Op.signal (a : Op) (hn : 2≤n) (h : Tally.Holds x n q) (g : drop x n=a.load s)
    (l : a.legal q) (e : a.contact=some (t,r)) (d : Bool) :
    (steps x t (n+r)).toNat=a.apply q ∧
    let y := steps (assign x t (n+r) d) (a.ticks-t)
    Tally.Holds y (n+a.size) d.toNat ∧ drop y (n+a.size)=s := by
  dsimp only
  rw [bare]
  cases a with
  | unit sub d => cases e
  | short z =>
    cases e
    have v := Resolve.pin (pol:=z) (s:=s) h g
    rw [Resolve.mode,value] at v
    exact ⟨congrArg Bool.toNat v,Resolve.trial (pol:=z) (s:=s) hn h g d⟩
  | table f =>
    cases e
    have v := Decision.pin (f:=f) (s:=s) hn h g
    rw [value] at v
    exact ⟨congrArg Bool.toNat v,Decision.trial (f:=f) (s:=s) hn h g d⟩
  | gate b c =>
    cases e
    have v := Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.operate
      (b:=b) (c:=c) (s:=s) hn (tiny h l) g
    exact ⟨congrArg Bool.toNat v.1,Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.trial
      (b:=b) (c:=c) (s:=s) hn (tiny h l) g d⟩

theorem contact (u v : Program) (a : Op) (b d : Bool) (s : Tape)
    (l : valid u b.toNat) (m : a.legal (result u b.toNat))
    (e : a.contact=some (t,r)) (w : valid v d.toNat) :
    let x := seed (u++a::v) b s
    let n := 16+widthOf u
    let y := steps (assign x (cost u+t) (n+r) d) (a.ticks-t+cost v)
    (steps x (cost u+t) (n+r)).toNat=a.apply (result u b.toNat) ∧
    Tally.Holds y (n+a.size+widthOf v) (result v d.toNat) ∧ drop y (n+a.size+widthOf v)=s := by
  obtain ⟨h,p⟩ := start (u++a::v) b s
  rw [compose,load] at p
  obtain ⟨f,g⟩ := execute u (by decide) h p l
  obtain ⟨j,k,z⟩ := a.signal (by omega) f g m e d
  dsimp only
  rw [steps_add,assign,steps_add _ (cost u),steps_add _ (a.ticks-t)]
  exact ⟨j,execute v (by omega) k z w⟩

end Field.Write.Mixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

import Rule30.LampStopCarrier29SelectRun

/-! An arbitrary three-entry table, with the same outer size and duration for all eight literal programs. -/
namespace Rule30.LampStop.Carrier29.Rearm.Select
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

structure Table where
  zero : Bool
  one : Bool
  many : Bool
  deriving Repr,DecidableEq

def Table.lookup (a : Table) : Nat → Bool
  | 0 => a.zero
  | 1 => a.one
  | _+2 => a.many

def Table.code : Table → Word
  | ⟨false,false,false⟩ => chain [basic (.add false),gate false,gate true,gate false]
  | ⟨false,false,true⟩ => chain [basic (.add false),gate true,gate false,gate false]
  | ⟨false,true,false⟩ => chain [gate false,basic (.add true),gate true,gate false]
  | ⟨false,true,true⟩ => chain [basic (.add true),gate true,gate false,gate false]
  | ⟨true,false,false⟩ => chain [gate true,basic (.add true),gate false,gate false]
  | ⟨true,false,true⟩ => chain [gate false,gate true,basic (.add true),gate false]
  | ⟨true,true,false⟩ => chain [gate true,gate false,basic (.add true),gate false]
  | ⟨true,true,true⟩ => chain [gate false,gate true,gate false,basic (.add true)]

theorem Table.geometry (a : Table) : a.code.size=3566 ∧ a.code.time=2581 := by
  obtain ⟨x,y,z⟩ := a
  cases x <;> cases y <;> cases z <;> exact ⟨rfl,rfl⟩

theorem Table.correct (a : Table) (k : Nat) : a.code.action k=(a.lookup k).toNat := by
  obtain ⟨x,y,z⟩ := a
  match k with
  | 0 => cases x <;> cases y <;> cases z <;> rfl
  | 1 => cases x <;> cases y <;> cases z <;> rfl
  | i+2 => cases x <;> cases y <;> cases z <;> rfl

theorem Table.next {x : Row} {n k : Nat} {s : Tape} (a : Table)
    (h : Machine x n k (a.code.install s)) :
    Machine (frame x 2581) (n+3566) (a.lookup k).toNat s := by
  have e := a.code.run h
  rw [a.geometry.1,a.geometry.2,a.correct] at e
  exact e

theorem Table.series {x : Row} {n k : Nat} {s : Tape} (a b : Table)
    (h : Machine x n k ((join a.code b.code).install s)) :
    let t := frame x 2581
    let u := t (1-↑(n+3566:Nat))
    u=(!a.lookup k) ∧ Machine (frame t 2581) (n+7132)
      (if u then b.zero else b.one).toNat s := by
  have g := a.next (s:=b.code.install s) h
  have j := pulse_first g.live 0 (Nat.zero_le _)
  rw [show (29:Nat)*0=0 by decide,Ruler.origin] at j
  have p : decide (0=(a.lookup k).toNat)=(!a.lookup k) := by cases a.lookup k <;> rfl
  rw [p] at j
  dsimp only
  refine ⟨j,?_⟩
  rw [j]
  have f := b.next g
  rw [show n+3566+3566=n+7132 by omega] at f
  cases e : a.lookup k <;> rw [e] at f <;> exact f

end Rule30.LampStop.Carrier29.Rearm.Select

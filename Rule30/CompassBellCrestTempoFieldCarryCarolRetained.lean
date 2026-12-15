import Rule30.CompassBellCrestTempoFieldCarryCarolDistance

/-! The generated write survives a remote veto. Its parser, table, duration, earliest complete successor, data pins and exposed pair refer to the modified trajectory. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (flag key shape pins)
open Watched.Control.Seven.Edge.Sound (beat face)

def aperture (y : Nat → Row) (j u : Nat) : Row := fun i => y (time j+2*u) (i+↑(2*u:Nat))
def Written (y : Nat → Row) (j : Nat) :=
  let c := hit j
  let r := aperture y j
  y (time j) (place j+33)=true ∧
  Binary.table c 4 (r 0)=flag ∧ Binary.parse c 4 (r 0) 0 [true]=true ∧
  Binary.Move c shape (r 0) 85 ∧
  (∀u<85,Binary.parse c 4 (r u) 1 flag≠true) ∧
  Binary.parse c 4 (r 85) 1 flag=true ∧
  pins (distance j) (y (writeTime j))=key ∧
  y (time j+182) (place j+212)=true ∧ y (time j+182) (place j+210)=true

variable {x : Row} {y : Nat → Row} {j k u : Nat} {w : Word}

theorem fixed.agree (q : fixed x j y) (l : u≤91) (i : Int) (g : place j<i) :
    aperture y j u i=strip x j u i := by
  rw [aperture,q _ (by omega) _ (by omega),run_add]
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 7000000 in
theorem frontier (j : Nat) : (hit j).tap 10=place j+16 := by
  rw [hit,Canal.Chime.atTap _ _ 10 15 (by decide +kernel),position]
  omega

theorem fixed.read (q : fixed x j y) (l : u≤91) (g : Binary.bits (hit j) 4 k w≤10) :
    Binary.parse (hit j) 4 (aperture y j u) k w=true ↔
      Binary.parse (hit j) 4 (strip x j u) k w=true := by
  rw [Binary.parse,Binary.parse,Fast.Clock.check,Fast.Clock.check,
    Fast.Clock.band,Fast.Clock.band]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro h
  have r : place j<i := by
    rcases Nat.lt_or_eq_of_le g with v|v
    · have d := (hit j).decreasing v
      have := frontier j
      omega
    rw [v,frontier] at h
    omega
  rw [q.agree l _ r]

theorem fixed.table (q : fixed x j y) :
    Binary.table (hit j) 4 (aperture y j 0)=Binary.table (hit j) 4 (strip x j 0) := by
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  apply q.agree (by decide)
  change place j<Canal.site (distance j)+39+↑i.val
  rw [position];omega

theorem width (j : Nat) :
    Binary.bits (hit j) 4 0 [true]≤10 ∧ Binary.bits (hit j) 4 1 flag≤10 := by
  have lo : 3≤Nat.log2 9 := (Nat.le_log2 (by decide)).mpr (by decide)
  have hi : Nat.log2 9<4 := (Nat.log2_lt (by decide)).mpr (by decide)
  unfold Binary.bits Binary.capacity
  rw [show (hit j).E=9 from rfl,show Nat.log2 9=3 by omega]
  decide +kernel

theorem fixed.written (q : fixed x j y) (a : Band x j true) : Written y j := by
  obtain ⟨_,t,p,_⟩ := a.launch
  obtain ⟨d,r,_⟩ := a.published
  rw [reader,a.bit,if_pos rfl] at t p d r
  have b := q.table.trans t
  have h := (q.read (by decide : 0≤91) (width j).1).mpr ((p _ _).mpr ⟨rfl,rfl⟩)
  refine ⟨(q 0 (by decide) _ (by omega)).trans a.bit,b,h,
    ⟨0,true,[],h,?_⟩,fun i l z => d i l ((q.read (by omega) (width j).2).mp z),
    (q.read (by decide : 85≤91) (width j).2).mpr ((r _ _).mpr ⟨rfl,rfl⟩),?_,?_,?_⟩
  · rw [Binary.wait,show shape.sum=4 from rfl,b];rfl
  · rw [pins,writeTime,q 170 (by decide) _ (by rw [position];omega),
      q 170 (by decide) _ (by rw [position];omega),q 170 (by decide) _ (by rw [position];omega),
      q 170 (by decide) _ (by rw [position];omega)]
    exact a.mark
  · rw [q _ (by decide) _ (by omega)];exact a.front.1
  rw [q _ (by decide) _ (by omega)];exact a.front.2

theorem suppressed (e : k<j) (a : Band x k false) (b : Band x j true) :
    let y := change x k 0 57
    Written y j ∧ (∀t,face (y t)=beat t) :=
  ⟨(missFixed e).written b,a.closed⟩

end Rule30.ForwardLoom.Carol

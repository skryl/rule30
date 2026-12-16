import Rule30.DoubleRelayBobbinTrackQuietRelaySource

/-! One actual Quiet command meets its own approaching eastern clock.
The gap fixes the delay to the generated bit and to physical dispatch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open TrackBeacon (clock)
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat) (pol : Bool)
local notation "I" => half p w r k
local notation "X" => source p w r k n pol
local notation "B" => List.headD (line p w k) false

def channel := install (gap k) n I X

theorem point (s : Nat) (j : Int) (g : position k s≤j) :
    let z := j+shift p w r k n+1
    run (channel p w r k n pol) (s+1) z=
      (run (board w) s j ^^ (decide (position k s=j) && calibrate (gap k) pol)) := by
  intro z
  have e := align p w r k n s
  rw [channel,upper _ _ _ _ _ _ (by unfold z;omega)]
  by_cases f : position k s=j
  · rw [decide_eq_true f,Bool.true_and,←translated p w r k n s j]
    rw [show z=origin (gap k) n I+↑(s+1:Nat) by unfold z;omega]
    have h := (version p w r k n pol (s+1)).1
    rw [h]
    congr 2
    omega
  rw [decide_eq_false f,Bool.false_and,Bool.xor_false,(version p w r k n pol (s+1)).2 _
    (by unfold z;omega)]
  exact translated p w r k n s j

theorem prior (s j : Nat) (g : j<k) :
    run (channel p w r k n pol) (s+1) (position j s+shift p w r k n+1)=
      Quiet.ray (board w) j s := by
  have e : position k s<position j s := by
    have t := clock.decreasing (show j+1<k+1 by omega)
    unfold position
    omega
  rw [point _ _ _ _ _ _ _ _ (by omega),decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  rfl

theorem earlier (j : Nat) (g : j<k) :
    let s := Relay.date p w r j
    run (channel p w r k n pol) (s+1) (position j s+shift p w r k n+1)=
      (line p w j).headD false := by
  intro s
  rw [prior _ _ _ _ _ _ _ _ g]
  exact retry_bits p w r j

theorem alarm (l : 1≤k) :
    Spare.Output (channel p w r k n pol) (depth (gap k)+I) n (B == pol) := by
  have h := output (pair p w r k n pol l).window
  rwa [corrected] at h

theorem read (l : 1≤k) :
    let y := channel p w r k n pol
    let T := endTick (gap k) I
    let a := site (gap k) n I
    run y (2*I) a=(B ^^ calibrate (gap k) pol) ∧
    run y T (Solo.Gate.port T n)= !(B == pol) ∧
    (Welcome.seen y ↔ B=pol) := by
  have e := pair p w r k n pol l
  have f := delivery e.window
  rw [corrected] at f
  exact ⟨e.start.bit,f,(alarm p w r k n pol l).1.trans beq_iff_eq⟩

theorem toggles (l : 1≤k) :
    let y := channel p w r k n pol
    (∃s,Welcome.five (fun t => edit (gap k) n I y t 73) s) ↔ ¬Welcome.seen y :=
  (pair p w r k n pol l).toggles

theorem replay (l : 1≤k) (a : gap k%4≤1) (ps : Spare.Edits) (e : ps.length≤depth (gap k)+1) :
    let y := channel p w r k n pol
    let q := Spare.tally (B ^^ calibrate (gap k) pol) (decide (gap k%4=0)) ps
    (∃s,Welcome.five (fun t => play (gap k) n I y ps t 73) s) ↔ q.1=q.2 :=
  (pair p w r k n pol l).replay a ps e

theorem collision (l : 1≤k) (a : gap k%4=0) :
    let y := channel p w r k n pol
    let T := endTick (gap k) I
    let J := Solo.Gate.port T n
    (∀s<(Spare.duration (depth (gap k))-2),run y (2*I+s) (ray (gap k) n I+↑s+3)=false) ∧
    run y (T-2) (J+1)=true ∧ run y (T-2) J= !(B == pol) := by
  intro y T J
  have e := (pair p w r k n pol l).start.hit a
  have h : (B ^^ calibrate (gap k) pol)=(B == pol) := by
    have q := corrected (gap k) pol B
    rwa [accept,if_pos a] at q
  have u : 2*I+(Spare.duration (depth (gap k))-2)=T-2 := by
    have f := time (gap k) I
    unfold Spare.duration at *
    unfold T
    omega
  have g := atEnd (gap k) n I
  change _=J at g
  refine ⟨?_,?_,?_⟩
  · intro s d
    rw [run_add]
    exact e.1 s d
  · rw [←u,run_add,show J+1=ray (gap k) n I+↑(Spare.duration (depth (gap k))-2:Nat)+3 by
      unfold Spare.duration at g ⊢;omega]
    exact e.2.1
  rw [←u,run_add,←h,show J=ray (gap k) n I+↑(Spare.duration (depth (gap k))-2:Nat)+2 by
      unfold Spare.duration at g ⊢;omega]
  exact e.2.2

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet

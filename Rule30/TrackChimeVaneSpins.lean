import Rule30.TrackChimeVaneBoard

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! The incoming register makes 146 physical westward Holly moves.
A position-dependent word check certifies every intermediate label. -/

open Holly.Home.Sixteen (phase next)

def aligned (z : Nat) (i : Nibble) (k : Nat) :=
  Packet.agree (Holly.Home.Sixteen.span i) (z >>> (29+23*k)) (code i)

def stages (z : Nat) (i : Nibble) : Nat → Bool
  | 0 => aligned z i 0
  | k+1 => aligned z i (k+1) && stages (evolve z 16) (Holly.Home.Sixteen.next i) k

variable {z k j : Nat} {i : Nibble} {x : Row} {s : Int} {b : Bool}

theorem window (g : Has x s (67+32*k) z) (e : aligned z i k=true) :
    Has x (s+↑(29+23*k:Nat)) (Holly.Home.Sixteen.span i) (code i) := by
  have t : Holly.Home.Sixteen.span i≤38 := (by decide +kernel : ∀q,Holly.Home.Sixteen.span q≤38) i
  have a : Has x (s+↑(29+23*k:Nat)) 38 (z >>> (29+23*k)) := by
    intro u l
    rw [Nat.testBit_shiftRight,g _ (by omega)]
    congr 1
    omega
  exact a.replace t e

theorem nextAt (i : Nibble) (j : Nat) :
    Holly.Home.Sixteen.phase (Holly.Home.Sixteen.next i) j=
      Holly.Home.Sixteen.phase i (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Holly.Home.Sixteen.phase,ih]
    rfl

theorem allStages (g : Has x s (67+32*k) z) (e : stages z i k=true) (l : j≤k) :
    let r := Holly.Home.Sixteen.phase i j
    Has (run x (16*j)) (s+29+23*↑k-7*↑j) (Holly.Home.Sixteen.span r) (code r) := by
  induction k generalizing j z i x s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero l,show s+29+23*↑(0:Nat)-7*↑(0:Nat)=s+↑(29+23*0:Nat) by omega]
    exact window g e
  | succ k ih =>
    rw [stages,Bool.and_eq_true] at e
    cases j with
    | zero =>
      rw [show s+29+23*↑(k+1:Nat)-7*↑(0:Nat)=s+↑(29+23*(k+1):Nat) by omega]
      exact window g e.1
    | succ j =>
      have w := ih (g.after (m:=67+32*k) 16 (by omega)) e.2 (j:=j) (by omega)
      simp only [nextAt,←run_add] at w
      rw [show 16*(j+1)=16+16*j by omega,
        show s+29+23*↑(k+1:Nat)-7*↑(j+1:Nat)=s+↑(16:Nat)+29+23*↑k-7*↑j by omega]
      exact w

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem flights (b : Bool) : stages (evolve (patch b) 482) (Gate.branch b) 146=true := by
  decide +revert +kernel

theorem spins (f : flight x b) (j : Nat) (l : j≤146) :
    let i := Holly.Home.Sixteen.phase (Gate.branch b) j
    Has (run x (482+16*j)) (3869-7*↑j) (Holly.Home.Sixteen.span i) (code i) := by
  have g := (show Has x 0 14013 (patch b) from f).after (m:=67+32*146) 482 (by decide)
  rw [run_add]
  exact allStages g (flights b) l

end Rule30.TrackChime.Vane

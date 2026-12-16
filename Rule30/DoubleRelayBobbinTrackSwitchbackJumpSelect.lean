import Rule30.DoubleRelayBobbinTrackSwitchbackJumpPeriod

/-! A three-opcode loop. A generated bit selects which of two
distinct unary instructions is applied to the next cell. This
realizes all two-input Boolean functions without a reload. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def dispatch (g : Bool → Bool → Bool) : Program := fun j =>
  if j%3=0 then 12 else compile (fun _=>g (decide (j%3=2)))

theorem period (g : Bool → Bool → Bool) : Loops (dispatch g) 0 3 := by
  refine ⟨by decide,fun j _=>?_⟩
  simp [dispatch]

theorem selects (g : Bool → Bool → Bool) (b v : Bool) :
    eval (dispatch g 0) true b=b ∧
      eval (dispatch g (advance 0 b)) b v=g b v := by
  constructor
  · rw [dispatch,if_pos (by decide)]
    cases b <;> decide
  unfold dispatch
  have a : advance 0 b%3≠0 := by cases b <;> decide
  have q : decide (advance 0 b%3=2)=b := by cases b <;> decide
  rw [if_neg a,q,correct]

def freshAt (x : Row) (b : Bool) := run x (interval true b) (site b)

def Admit (g : Bool → Bool → Bool) (x : Row) (b : Bool) :=
  let w := dispatch g
  Open w 0 x true ∧ x (site true)=b ∧
    (∀d,First d x (announced true b)) ∧
    Promise w (advance 0 b) x (announced true b) b

def Emit (g : Bool → Bool → Bool) (b v : Bool) (y : Row) :=
  let w := dispatch g
  let j := advance 0 b
  let r := g b v
  Open w j y b ∧ y (site b)=v ∧ (∀d,First d y (announced b r)) ∧
    Open w (advance j r) (run y (interval b r)) r

variable {g : Bool → Bool → Bool} {v : Bool}

theorem enter (a : Open (dispatch g) 0 x true) (h : x (site true)=b) :
    Admit g x b := by
  have e : choice (dispatch g) 0 x true=b := by
    rw [choice,h,(selects g b false).1]
  refine ⟨a,h,?_,?_⟩
  · intro d
    have p := first a d
    rwa [e] at p
  have p := firstPromise a
  rwa [e] at p

theorem second (a : Open (dispatch g) (advance 0 b) y b) (h : y (site b)=v) :
    Emit g b v y := by
  have e : choice (dispatch g) (advance 0 b) y b=g b v := by
    rw [choice,h,(selects g b v).2]
  refine ⟨a,h,?_,?_⟩
  · intro d
    have p := first a d
    rwa [e] at p
  have p := again a
  rwa [e] at p

theorem Admit.siteOpen (s : Admit g x b) :
    Open (dispatch g) (advance 0 b) (run x (interval true b)) b := by
  have p := s.2.2.2.1
  rwa [(timing ..).1] at p

theorem Admit.ordinary (s : Admit g x b) :
    Emit g b (freshAt x b) (run x (interval true b)) :=
  second s.siteOpen rfl

theorem Admit.report (s : Admit g x b) (d : Bool) :
    let r := g b (freshAt x b)
    let t := announced true b
    let j := advance (advance 0 b) r
    Next d x t (t+gap b r) ∧ Promise (dispatch g) j x (t+gap b r) r := by
  have p := s.2.2.2.follow d
  simp only [tap,(timing ..).1,(selects ..).2] at p
  exact p

/-- A second intervention changes only the contact. No other
cell, including the western commands, is adjusted. -/
theorem Admit.changed (s : Admit g x b) (v : Bool) :
    let y := run x (interval true b)
    let z := edit y b v
    (∀k : Int,k≠site b → z k=y k) ∧ Emit g b v z :=
  ⟨fun _ l=>if_neg l,second (edited s.siteOpen v) (if_pos rfl)⟩

namespace Pilot

theorem execute (g : Bool → Bool → Bool) (b : Bool) :
    Admit g (receiver (dispatch g) b) b ∧ Admit g (toggled (dispatch g) b) (!b) :=
  ⟨enter (ready _ _) (pin _ _),enter (switched _ _).1 (switched _ _).2⟩

theorem parity :
    dispatch (· ^^ ·) 0=12 ∧ dispatch (· ^^ ·) 1=12 ∧ dispatch (· ^^ ·) 2=3 :=
  by decide

set_option exponentiation.threshold 400000 in
theorem finite (g : Bool → Bool → Bool) :
    ∃s p,0<p ∧ s+p≤2^(2*(40037+45870*3))+1863 ∧
      ∀b,Birch.Exterior (board (dispatch g) b) s p ∧
        ∀i,1<i → board (dispatch g) b i=false :=
  patch (period g)

end Pilot
end Rule30.TrackChime.Switchback.Fork.Jump

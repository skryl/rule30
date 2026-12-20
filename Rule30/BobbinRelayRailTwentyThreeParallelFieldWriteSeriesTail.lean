import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteSeriesLive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The ordinary train can start after any finite prefix of pending
bits. A raw comparison, carry and data sample recover the prefix
trace. Every later release can be measured relative to an enabled
terminal pin after that prefix.
-/

namespace Field.Write.Series
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}


def terminal (a : Bits) (c : Bool) (j : Nat) := 12*index a c j+17
def Tail (a : Bits) (j : Nat) := ∀u≥j,a u=true

variable (a : Bits) (c : Bool)

theorem clock (j : Nat) : 12*index a c j=96*j+12*count a c j := by
  unfold index
  omega

theorem bound (j : Nat) : count a c j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [count]
    cases plus (a j) c <;> simp <;> omega

theorem status (j r : Nat) (l : r≤count a c j) :
    Machine.sample (row (board a c)) (96*j+12*r+9) (port j)=(count a c j==r) := by
  obtain ⟨h,p⟩ := pending a c (k:=8*j+r) (j:=j) (by unfold index;omega)
  rw [show 96*j+12*r=12*(8*j+r) by omega,Machine.ordinary,steps_add]
  have e : steps (board a c) (12*(8*j+r)) (port j)=false := by
    change drop _ (port j) 0=_
    rw [p]
    cases a j <;> rfl
  rw [zeroBit h e,index]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem latest (j : Nat) :
    Machine.sample (row (board a c)) (96*j+12*count a c j+6) (port j-1)=c ∧
    Machine.sample (row (board a c)) (96*j+12*count a c j+8) (ray j)=(!a j) := by
  have h := (carried a c j).mark
  rw [show port j=port j-1+1 by unfold port;omega] at h
  rw [Machine.ordinary,Machine.ordinary,←clock,steps_add]
  exact ⟨stored h,data a c (Nat.le_refl _)⟩

theorem unlimited (d : Tail a j) : drop (board a c) (port j)=slot true stock := by
  rw [literal,d j (Nat.le_refl _)]
  apply congrArg (slot true)
  funext r
  rw [rules,d _ (by omega)]
  rfl

theorem present (d : Tail a j) :
    Machine.sample (row (board a c)) (terminal a c j) (ray j)=c := by
  have h := (Gate.tracePin (by unfold port;omega) (carried a c j)
    (unlimited a c d) (Nat.le_refl _)).2.1
  rw [Machine.ordinary]
  simpa [ray,terminal] using h

theorem replay (d : Tail a j) (b : Bool) (k r : Nat) (l : r≤amount b (k+1)) :
    let t := terminal a c j
    let y := Rec.trial (row (board a c)) t (↑t-↑(ray j)) b
    let follow := fun u : Nat => Rule30.run y u (↑(t+u:Nat)-↑(ray (j+1+k)))
    let base := 79+96*k+12*r
    follow (base+17)=(b || !(amount b (k+1)==r)) ∧ follow (base+20)=(amount b (k+1)==r) := by
  obtain ⟨h,p⟩ := renewed (carried a c j) (unlimited a c d) b k
  let t := terminal a c j
  have g (u : Nat) := Rec.placed (board a c) (ray j) t b (t+u) (ray (j+1+k)) (by omega)
  have f := Gate.tracePin (by unfold port;omega) h p l
  simp only [Nat.add_sub_cancel_left,Rec.edited,run_eq] at g
  dsimp only
  rw [←g,←g,Nat.add_assoc (79+96*k),Nat.add_assoc (79+96*k),
    steps_add _ (79+96*k),steps_add _ (79+96*k)]
  exact f.2

end Field.Write.Series

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

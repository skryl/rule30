import Rule30.DoubleRelayBobbinTrackSwitchbackFork

/-! A fixed row program emits a pair of announcements, chooses its
next input port according to the previous answer, then stores precisely
one new physical bit. All other detector starts are excluded. -/
namespace Rule30.TrackChime.Switchback.Fork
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

def Clip (x : Row) (n : Nat) (p : Nat → Prop) :=
  Blank x ∧ (Blank (run x n) → ∀d t,t<n → (mark d x t ↔ p t))

variable {p q r : Nat → Prop}

def glue (n : Nat) (p q : Nat → Prop) (t : Nat) := if t<n then p t else q (t-n)

theorem Clip.append (a : Clip x n p) (b : Clip (run x n) m q) :
    Clip x (n+m) (glue n p q) := by
  refine ⟨a.1,?_⟩
  intro g d t u
  rw [run_add] at g
  by_cases e : t<n
  · rw [glue,if_pos e]
    exact a.2 b.1 d t e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [mark,Beacon.Long.shift,glue,if_neg e,Nat.add_sub_cancel_left]
  exact b.2 g d v (by omega)

theorem Clip.rename (a : Clip x n p) (g : ∀t,t<n → (p t ↔ r t)) : Clip x n r :=
  ⟨a.1,fun z d t u=>(a.2 z d t u).trans (g t u)⟩

theorem single (a : Frame 17 x n i) : Clip x n (fun t=>i=5 ∧ t=2109) :=
  ⟨a.blank,fun g d _=>a.exact g d⟩

def body (y : Row) :=
  tape .prepare (tape .first (tape .swap (tape .second
    (ForwardLoom.B75.Diagonal.issue (tape .save y)))))

theorem bodySame {j : Int} (l : j<0) (q : ∀k : Int,j+124199≤k → k<0 → x k=y k) :
    body x j=body y j := by
  apply same _ l
  intro u a p
  apply same _ p
  intro v c d
  apply same _ d
  intro w e f
  apply same _ f
  intro r g h
  apply ForwardLoom.B75.Diagonal.same h
  intro s z l
  apply same _ l
  intro i m n
  simp only [cost] at *
  exact q _ (by omega) n

theorem round (a : Ready x (body y) (saved b)) :
    Ready (run x 124199) y (saved (sense x b)) ∧ Clip x 124199 (pair b) ∧
    Ready (run x 82872) (ForwardLoom.B75.Diagonal.issue (tape .save y)) (late b) := by
  obtain ⟨p,q,r,s,z,_⟩ := steps b
  unfold body at a
  have e := applied a
  rw [p] at e
  have f := applied e
  rw [q] at f
  have g := applied f
  rw [r] at g
  have h := applied g
  rw [s] at h
  have k := gate h
  have m := applied k
  rw [z,sample] at m
  simp only [←run_add] at m
  have endStep (x : Row) (b : Bool) : run x
      (cost .prepare+cost .first+cost .swap+cost .second+(if b then 12996 else 12974))
      (site b)=sense x b := by
    unfold sense
    cases b <;> rfl
  rw [endStep] at m
  refine ⟨m,?_,?_⟩
  · have u := (single (frame a)).append ((single (frame e)).append
      ((single (frame f)).append ((single (frame g)).append
      ((single (gateFrame h)).append (single (frame k))))))
    apply u.rename
    intro t v
    have w : ∀b e,branch b e≠5 := by decide +kernel
    cases b <;> simp [glue,cost,pair,late,early,saved,w] <;>
      (repeat split) <;> omega
  rw [←run_add,←run_add,←run_add] at h
  exact h

end Rule30.TrackChime.Switchback.Fork

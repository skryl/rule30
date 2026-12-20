import Rule30.GridRevisitVisitQuadPulseEdit

/-!
If a receiver responds to an edit on an intermediate cell, that same intervention remains valid on finite prefixes of arbitrarily delayed executions, with the specified next operand left intact.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse
open Arithmetic (Agree)
open Twin.Stage

def set (x : Tape) (n t i : Nat) (z : Bool) :=
  RingScan.replace (steps x t) (n+i) z

def ContactReceiver (a : Tape) (h : Bool) (t i d w : Nat) (s : Tape) :=
  ∀ {x : Tape} {n : Nat},2≤n → Future x n (edge h) → drop x n=a → ∀ z : Bool,
    Running (steps (set x n t i z) d) (n+w) 0 z ∧ drop (steps (set x n t i z) d) (n+w)=s

variable {x y a s : Tape} {n i t k d w : Nat} {h b c : Bool}

theorem agreement (u : Agree k x y) (n t i : Nat) (z : Bool) :
    Agree k (set x n t i z) (set y n t i z) := by
  intro j l
  rw [set,set,RingScan.replace,RingScan.replace,same u t _ l]

theorem chosen (q : ContactReceiver a h t i d w s) (r j : Nat) (z : Bool) :
    let n := port (w+r) j
    let m := rounds (w+r) j
    let x := deck (w+r) j a h
    let y := set x n (date m+t) i z
    Running (steps y d) (n+w) 0 z ∧ Agree r (drop (steps y d) (n+w)) s := by
  let n := port (w+r) j
  let u := steps (deck (w+r) j a h) (date (rounds (w+r) j))
  let v := Rec.concat u n a
  obtain ⟨g,f⟩ := timed (m:=2) (k:=w+r) (u:=3*j) (launch (w+r) j a h).1
    (inputFixed (w+r) j a h)
  have p : 2≤n := by unfold n port;omega
  have e : Agree (n+w+r) u v := by
    intro l y
    by_cases a : l<n
    · exact (if_pos a).symm
    unfold v
    rw [Rec.concat,if_neg a]
    have s : drop u n (l-n)=_ := f (l-n) (by omega)
    rwa [drop,Nat.add_sub_of_le (by omega)] at s
  have ff := Race.Guard.agree (y:=v) p g (fun l a => e _ (by omega))
  obtain ⟨a,b⟩ := q p ff (Rec.tail _ _ _) z
  have y := same (agreement e n t i z) d
  dsimp only
  rw [set,steps_add]
  refine ⟨⟨rfl,⟨Race.Guard.agree (by omega : 2≤n+w) a.mark.future
    (fun l v => (y _ (by omega)).symm)⟩⟩,?_⟩
  rw [←b]
  exact fun l v => y _ (by omega)

theorem physical (x : Tape) (n t i : Nat) (z : Bool) (j k : Nat) :
    let y := Rec.trial (row x) t (↑t-↑(n+i:Nat)) z
    Rule30.run y j (↑(t+j:Nat)-↑k)=steps (set x n t i z) j k := by
  have v := Rec.placed x (n+i) t z (t+j) k (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq] at v
  exact v.symm

end Quad.Pulse

end Rule30.Grid.Revisit.Visit

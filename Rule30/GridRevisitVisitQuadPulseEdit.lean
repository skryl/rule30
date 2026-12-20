import Rule30.GridRevisitVisitQuadPulseBoard

/-!
A diagnostic replacement of a single bit generated at the terminal command changes the returned marker and keeps the same finite continuation. The hypotheses are the ordinary unedited input and a second receiver differing only at the contact site.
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

variable {x a z s : Tape} {d w n i m r j : Nat} {f h b c : Bool}

def Pin (a z : Tape) (i : Nat) (b : Bool) := ∀r,z r=if r=i then b else a r

theorem assign (p : Pin a z i b) (hn : 2≤n) (g : Future x n (edge h))
    (u : Agree (w+r) (drop x n) a) (q : Receiver z h d w f s) :
    let y := RingScan.replace x (n+i) b
    Running (steps y d) (n+w) 0 f ∧ Agree r (drop (steps y d) (n+w)) s := by
  let y := RingScan.replace x (n+i) b
  have e : Future y n (edge h) :=
    Race.Guard.agree hn g (fun l t => (if_neg (by omega : l≠n+i)).symm)
  apply short q hn e
  intro k l
  unfold y
  rw [p,drop,RingScan.replace]
  by_cases a : k=i
  · rw [a,if_pos rfl,if_pos rfl]
  rw [if_neg (by omega),if_neg a]
  exact u k l

def trial (k j : Nat) (a : Tape) (h : Bool) (i : Nat) (b : Bool) :=
  RingScan.replace (steps (deck k j a h) (date (rounds k j))) (port k j+i) b

theorem altered (p : Pin a z i b) (q : Receiver z h d w f s) (r j : Nat) :
    let y := trial (w+r) j a h i b
    let n := port (w+r) j
    Running (steps y d) (n+w) 0 f ∧ Agree r (drop (steps y d) (n+w)) s := by
  obtain ⟨g,u⟩ := timed (m:=2) (k:=w+r) (u:=3*j) (launch (w+r) j a h).1
    (inputFixed (w+r) j a h)
  exact assign p (by unfold port;omega) g u q

theorem literal (a : Tape) (h b : Bool) (w r j t k i : Nat) :
    let x := deck (w+r) j a h
    let n := port (w+r) j
    let l := date (rounds (w+r) j)
    let y := Rec.trial (row x) l (↑l-↑(n+i:Nat)) b
    Rule30.run y t (↑(l+t:Nat)-↑k)=steps (trial (w+r) j a h i b) t k := by
  let x := deck (w+r) j a h
  let n := port (w+r) j
  let l := date (rounds (w+r) j)
  have v := Rec.placed x (n+i) l b (l+t) k (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq] at v
  exact v.symm

theorem setB (a b : Bool) (s : Tape) : Pin (Route.board a s) (Route.board b s) 38 b := by
  intro j
  rw [Route.independent b,Route.independent a]
  split <;> simp_all

theorem switch (r j : Nat) (b h v : Bool) (s : Tape) :
    let y := trial (190+r) j (Route.board b s) h 38 v
    let n := port (190+r) j
    Running (steps y 142) (n+190) 0 (h && v) ∧ Agree r (drop (steps y 142) (n+190)) s :=
  altered (setB b v s) (andGate h v s) r j

end Quad.Pulse

end Rule30.Grid.Revisit.Visit

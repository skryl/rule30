import Rule30.PentaTollSwiftWakeRulerReturn

/-!
Counterfactual check. Reverse exactly one generated sum, once, one
tick before an arbitrary visit. Every subsequent observation of that
same target changes precisely when at least one operand was high.
The unedited detector and evolution have no such intervention.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
open Ruler
set_option Elab.async false
set_option maxHeartbeats 1600000

def changed (w : List Inputs) (i m : Nat) :=
  Stream.flip (positionAt w i m) (center i m+1)

def response (w : List Inputs) (i m d : Nat) :=
  view (run (changed w i m) (date (depth i) (m+d)-before i m))
    (path (date (depth i) (m+d)))

variable {w : List Inputs} {i m k : Nat} {p : Inputs} {x : Row} {b : Int}

theorem oneChange (w : List Inputs) (i m : Nat) :
    changed w i m (center i m+1)≠positionAt w i m (center i m+1) ∧
    ∀ r,r≠center i m+1 → changed w i m r=positionAt w i m r :=
  Stream.single _ _

theorem blank (w : List Inputs) (i m : Nat) : Clear (changed w i m) (↑(before i m)) := by
  have a := Stream.clearAfter (clear w) (before i m)
  rw [Int.zero_add] at a
  exact Stream.clearFlip a (by unfold center depth;omega)

theorem shifted (h : Clear x b) (k n : Nat) :
    view (run x (2^k*n+1)) (b+↑(2^k*n+1:Nat)-↑k) ↔ view (run x 1) (b+1-↑k) := by
  have same (r : Int) (v : 0≤r) :
      run x (2^k*n+1) (b+↑(2^k*n+1:Nat)-↑k+r)=run x 1 (b+1-↑k+r) := by
    have a := (returnAt h k).repeatAt n 1 (b-↑k+r) (by omega)
    rw [frame,frame,show b-↑k+r+↑(2^k*n+1:Nat)=b+↑(2^k*n+1:Nat)-↑k+r by omega,
      show b-↑k+r+↑(1:Nat)=b+1-↑k+r by omega] at a
    exact a
  have e := same 0 (by decide)
  rw [Int.add_zero,Int.add_zero] at e
  rw [view,view,e,same 5 (by decide),same 6 (by decide),same 7 (by decide)]

theorem replayed (w : List Inputs) (i m d : Nat) :
    response w i m d ↔ view (run (changed w i m) 1) (center i m) := by
  have e : date (depth i) (m+d)=before i m+(2^(depth i)*(2*d)+1) := by
    unfold date before
    rw [show 2*(m+d)+1=2*m+1+2*d by omega,Nat.mul_add]
    omega
  rw [response,location,e,Nat.add_sub_cancel_left,Int.natCast_add,
    shifted (blank w i m),center]

theorem nextValue (h : w[i]?=some p) (m : Nat) :
    run (changed w i m) 1 (center i m)=(p.out ^^ (p.a || p.b)) := by
  obtain ⟨s,y,c⟩ := inputAgain h m
  change localRule (changed w i m (center i m-1)) (changed w i m (center i m))
    (changed w i m (center i m+1))=_
  rw [(oneChange w i m).2 _ (by omega),(oneChange w i m).2 _ (by omega),c,y,
    changed,Stream.flip,if_pos rfl,s,Inputs.sum,Inputs.out]
  cases p.a <;> cases p.b <;> cases p.c <;> decide

theorem unchangedGuard (h : w[i]?=some p) (m : Nat) :
    guard (run (changed w i m) 1) (center i m) := by
  have eq (u : Int) (b : 2<u) :
      run (changed w i m) 1 (center i m+u)=run (positionAt w i m) 1 (center i m+u) :=
    light_cone (fun j l _ => (oneChange w i m).2 j (by omega))
  rw [guard,eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)]
  exact tagged h m

theorem answer (h : w[i]?=some p) (m d : Nat) :
    response w i m d ↔ (p.out ^^ (p.a || p.b))=true := by
  rw [replayed,view,nextValue h m]
  exact ⟨And.left,fun e => ⟨e,unchangedGuard h m⟩⟩

theorem sensitivity (h : w[i]?=some p) (m d : Nat) :
    (¬(response w i m d ↔ signal w (date (depth i) (m+d)))) ↔ (p.a || p.b)=true := by
  rw [answer h,reading h]
  exact (show ∀ x y : Bool,(¬((x ^^ y)=true ↔ x=true)) ↔ y=true by decide) _ _

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate

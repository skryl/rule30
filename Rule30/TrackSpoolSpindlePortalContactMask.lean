import Rule30.TrackSpoolSpindlePortalContactPrefix

/-!
An arbitrarily wide stream of physical decisions. A literal entry
of one makes the first high on the side ray. It then removes the
last possible dependence of the fastest route on the selector.
A later effect by a slower route is not ruled out.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v : List Op} {k n d : Nat} {w : Tape}

def testCell (v : List Op) (k n : Nat) (a : Bool) (w : Tape) (d : Nat) :=
  let t := Restart.delay v+15*k
  Rule30.run (array v n a w) (t+(d+2)) (↑t-2-↑d)

def outgoing (v : List Op) (k n : Nat) (a : Bool) (w : Tape) (d : Nat) :=
  let t := Restart.delay v+15*k
  Rule30.run (array v n a w) (t+(d+2)) (↑t-1-↑d)

theorem observe (v : List Op) (k n : Nat) (a : Bool) (w : Tape) (d : Nat) :
    side (armed v k n a w) (d+1)=testCell v k n a w d ∧
    Ruler.frame (armed v k n a w) (d+2) (Signal.head (d+1))=outgoing v k n a w d := by
  rw [side,armed,←Ruler.add,testCell,outgoing]
  constructor <;> rw [Ruler.frame] <;> congr 1 <;> simp only [Signal.side,Signal.head] <;> omega

theorem Open.cell (h : Open v k n) (a : Bool) (l : d<n) (q : Zero w d) :
    testCell v k n a w d=w d := by
  rw [←(observe v k n a w d).1,side,Signal.stored (h.ready a w) (h.upTo q a l) (by omega)]
  exact h.pin q a l

theorem Open.quiet (h : Open v k n) (a : Bool) (w : Tape) (l : d≤n) :
    (∀j,j<d → testCell v k n a w j=false) ↔ Zero w d := by
  induction d with
  | zero => exact ⟨fun _ _ r=>by omega,fun _ _ r=>by omega⟩
  | succ d ih =>
    constructor
    · intro p
      have u := (ih (by omega)).1 (fun j t=>p j (by omega))
      intro i s
      by_cases r : i=d
      · rw [r,←h.cell a (by omega) u];exact p _ (by omega)
      exact u i (by omega)
    intro p j t
    rw [h.cell a (by omega) (fun i g=>p i (by omega))]
    exact p j t

theorem Open.route (h : Open v k n) (w : Tape) (l : d≤n) :
    outgoing v k n false w d≠outgoing v k n true w d ↔ Zero w d := by
  let x := armed v k n false w
  let y := armed v k n true w
  have s : Signal.emitted x≠Signal.emitted y := by
    unfold x y;rw [h.send,h.send];decide
  rw [←(observe v k n false w d).2,←(observe v k n true w d).2]
  change hit x y (d+1) ↔ _
  constructor
  · intro g
    have r := (continues (h.common w) s (h.ready _ _) _).1 g
    refine (h.quiet false w l).1 ?_
    intro j t
    rw [←(observe v k n false w j).1]
    exact r _ (by omega)
  intro u
  exact openPath (h.common w) s (h.ready _ _) (h.path u false l)

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

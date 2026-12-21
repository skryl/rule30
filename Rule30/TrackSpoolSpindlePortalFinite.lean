import Rule30.TrackSpoolSpindlePortalBound

/-!
All ranks and visits use one finite Rule 30 input. The ordinary
transition and the intervention are separate statements. Replacing
a control packet leaves the currently stored high bit unchanged.
The following high value and control packet both change.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

variable {r s j m d : Nat} {a b : Bool} {v : List Op}

theorem literal (v : List Op) (a : Bool) (r s : Nat) (z : Int) :
    stage v a r s z=Rule30.run (start v a r) (Restart.delay v+visit s)
      (↑(Restart.delay v+visit s:Nat)-↑(cut v+31:Nat)+z) :=
  site ..

theorem later (v : List Op) (a : Bool) (r s t : Nat) :
    Ruler.frame (stage v a r s) t=localAt v a r (visit s+t) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    funext z
    rw [HeadPilot.tick,ih]
    unfold localAt
    rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc,liveStep]

theorem next (v : List Op) (a : Bool) (r s d : Nat) :
    Ruler.frame (stage v a r s) (32*d)=stage v a r (s+d) := by
  rw [later,show visit s+32*d=visit (s+d) by unfold visit;omega];rfl

theorem wired (h : Restart.Valid v (0,a)) (r : Nat)
    (l : visit (s+d)≤date (Board.count v a)) :
    Locked (stage v a r s) (32*d) := by
  intro t p
  rw [later,retained _ _ _ _ _ (by omega),retained _ _ _ _ _ (by omega)]
  have e := (active h r).locked l t p
  rw [resume] at e
  exact e

theorem controlAt (h : Restart.Valid v (0,a))
    (l : visit (s+2^j)≤date (Board.count v a)) (e : value r s=2^j*m) :
    Controls (stage v a r s) j m := by
  intro z p q
  rw [stage,retained _ _ _ _ _ (by have := fit l;omega)]
  exact (active h r).controls (s:=s)
    (by have := Nat.two_pow_pos j; unfold visit at *;omega) e z p q

theorem advance (h : Restart.Valid v (0,a))
    (l : visit (s+2^j)≤date (Board.count v a)) (e : value r s=2^j*m) :
    let y := stage v a r s
    let z := stage v a r (s+2^j)
    lo j y=decide (m%2=1) ∧ lo j z=(!lo j y) ∧
    hi j z=(hi j y ^^ changeAt j y) ∧ Controls z j (m+1) := by
  have g := controlAt h l e
  have u := g.run (wired h r l)
  rw [Board.next] at u
  refine ⟨g.low,?_,u.2,u.1⟩
  rw [u.1.low,g.low]
  by_cases a : m%2=1
  · simp [a,show (m+1)%2=0 by omega]
  simp [a,show (m+1)%2=1 by omega]

theorem trial (h : Restart.Valid v (0,a))
    (l : visit (s+2^j)≤date (Board.count v a)) (e : value r s=2^j*m) :
    let y := stage v a r s
    let z := stage v a r (s+2^j)
    let u := swap j y
    let w := Ruler.frame u (32*2^j)
    lo j u=(!lo j y) ∧ hi j u=hi j y ∧ hi j w=(!hi j z) ∧
    Controls z j (m+1) ∧ Controls w j (m+2) ∧
    ∀t k,q.tap j<k → Ruler.frame u t k=localAt v a r (visit s+t) k := by
  have g := (controlAt h l e).action (wired h r l)
  rw [Board.next] at g
  refine ⟨(control _ _).1,(control _ _).2,g.2.2.2,g.1,g.2.1,?_⟩
  intro t k p
  rw [←later]
  exact Ruler.same (a:=q.tap j+1) (fun z l=>support j _ z (by omega)) t k (by omega)

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

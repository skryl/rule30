import Rule30.TrackSpoolSpindlePortalContactPlane

/-!
Compare two unedited programs at one shared launch. Every western
cell agrees there, including every loaded operand. The target is still
identical in the two runs one tick before the observed branch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {x y : Row} {k : Nat} {a c : Bool} {v : List Op}

theorem simultaneous (h : Restart.Valid v (0,a)) (r : Restart.Valid v (0,c))
    (i : Nat) (b : Bool) :
    let x := Ruler.frame (board v i a b) (Restart.delay v)
    let y := Ruler.frame (board v i c b) (Restart.delay v)
    Driven x (Board.count v a) ∧ Driven y (Board.count v c) ∧ ∀z,z<0 → x z=y z := by
  obtain ⟨s,p⟩ := alternate v i b
  have u := release h s
  have w := release r s
  dsimp only at u w
  rw [p,current] at u w
  exact ⟨u.1,w.1,fun z l=>(u.2 z l).trans (w.2 z l).symm⟩

theorem parallel (h : Restart.Valid v (0,a)) (r : Restart.Valid v (0,c))
    (i : Nat) (b : Bool) (g : k≤Board.count v a) (u : k≤Board.count v c) :
    ∀z,z<0 → atTime v i a b k z=atTime v i c b k z := by
  obtain ⟨p,t,s⟩ := simultaneous h r i b
  unfold atTime
  rw [Ruler.add,Ruler.add]
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Ruler.origin];exact s
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,Ruler.add]
    intro z l
    have a : Aligned (Ruler.frame (Ruler.frame (board v i a b) (Restart.delay v)) (15*k))
        (Ruler.frame (Ruler.frame (board v i c b) (Restart.delay v)) (15*k)) z :=
      fun y _ q=>ih (by omega) (by omega) y q
    exact a.block (p.beats k g) (t.beats k u) z (by omega) l

theorem separate {i m : Nat} (h : Restart.Valid v (0,a)) (r : Restart.Valid v (0,c))
    (b : Bool) (g : Board.count v a=2^i*m) (u : 2^i*m<Board.count v c) :
    let x := visit v i a b m
    let y := visit v i c b m
    (∀z,z<0 → x z=y z) ∧ Signal.emitted x=true ∧ Signal.emitted y=false ∧
    before i x=before i y ∧
    (after i x≠after i y ↔ rank i%2=1 ∨ old m b=false) := by
  have d := parallel h r i b (Nat.le_of_eq g.symm) (Nat.le_of_lt u)
  have q : before i (visit v i a b m)=before i (visit v i c b m) :=
    Aligned.preceding (fun z _ p=>d z p)
  have f := (launch h b (Nat.le_of_eq g.symm)).2.2.2
  have w := (launch r b (Nat.le_of_lt u)).2.2.2
  rw [decide_eq_true g] at f
  rw [decide_eq_false (Nat.ne_of_gt u)] at w
  refine ⟨d,f,w,q,?_⟩
  dsimp only
  rw [write h b (Nat.le_of_eq g.symm),write r b (Nat.le_of_lt u),q,
    decide_eq_true g,decide_eq_false (Nat.ne_of_gt u),guard,guard]
  by_cases z : rank i%2=0
  · rw [decide_eq_true z]
    have e : rank i%2≠1 := by omega
    simp only [e,false_or,Bool.true_and]
    exact (show ∀x y w : Bool, (x ^^ (y || (true ^^ w)))≠(x ^^ (y || (false ^^ w))) ↔ y=false
      by decide) _ _ _
  rw [decide_eq_false z]
  simp only [show rank i%2=1 by omega,true_or,Bool.false_and,Bool.false_or]
  exact (show ∀x y : Bool, (x ^^ (true ^^ y))≠(x ^^ (false ^^ y)) ↔ True by decide) _ _

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

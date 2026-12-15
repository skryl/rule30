import Rule30.TwoDuplexSignResume

/-! Reverse a completed X answer in the *actual installed row*.
The new continuation has no external reload, even at the alarm.
The auxiliary preimage used in the proof is never installed. -/
namespace Rule30.Two.Duplex.Signed
open Ruler
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm

def revise (r : Row) (t : Nat) (i : Int) (b : Bool) := change (run r t) (i+t) b

theorem residual {x : Row} {n t u : Nat} (a : guarded x n) (timeEq : t+u=8*n) (b : Bool)
    (g : frame (change (frame x t) (src n+2*u) b) u (src n+1)=true) :
    let z := revise (fitted x n) t (src n+2*u) b
    let q := frame (change (frame x t) (src n+2*u) b) u (src n)
    (detector.eventually z ↔ q=true) ∧
    (∀ r, t+r<time n → ¬detector.fires (run z r)) ∧
    (detector.fires (run z (time n-t)) ↔ q=true) := by
  let y := resume x n t u b
  obtain ⟨h,eq,j⟩ := continuation a timeEq b g
  have e : revise (fitted x n) t (src n+2*u) b=run (fitted y n) t := by
    funext i
    have f := congrFun eq (i-t)
    change frame (fitted y n) t (i-t)=_ at f
    rw [frame,change,frame,Int.sub_add_cancel] at f
    simp only [revise,change,show i=src n+2*u+t ↔ i-t=src n+2*u by omega]
    exact f.symm
  have bound := finish.bound n
  have le : t≤time n := by unfold time;omega
  have fire : detector.fires (run (run (fitted y n) t) (time n-t)) ↔
      frame (change (frame x t) (src n+2*u) b) u (src n)=true := by
    rw [← run_add,Nat.add_sub_of_le le,fitted,mount.fires h,← j]
  dsimp only
  rw [e]
  refine ⟨⟨?_,fun q => ⟨_,fire.mpr q⟩⟩,?_,fire⟩
  · rintro ⟨r,d⟩
    rw [← run_add] at d
    rw [← j]
    exact (mount.eventually h).mp ⟨_,d⟩
  intro r lo
  rw [← run_add]
  exact mount.before h _ lo

variable {l k x y : Nat}

theorem Result.arrival {w : Row} {i : Int} {p : Policy} {b : Bool} (h : Result w i l y p b) :
    frame w (8*(2+l)) (i-16*(2+l:Int))=bad y (p b) ∧
    frame w (8*(2+l)) (i-16*(2+l:Int)+1)=true := by
  obtain ⟨_,_,_,_,_,f,_,g⟩ := h
  unfold rejected Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.last at f
  rw [← add,← add,show 8+(8+8*l)=8*(2+l) by omega,
    show i-16-16-16*l=i-16*(2+l:Int) by omega] at f g
  exact ⟨f,g⟩

def site (k l : Nat) := origin (stages k l)-8*k
def edit (p : Policy) (k l x y : Nat) (b : Bool) :=
  change (run (watch p k l x y true) (8*k)) (site k l) b

theorem response (p : Policy) (a : space false k x) (s : room l y) (b : Bool) :
    let after : Row := fun i => edit p k l x y b (i+↑(8*k:Nat))
    let j := origin (stages k l)
    run (watch p k l x y true) (8*k) (site k l)=decide (x=0) ∧
    Result after (pos j k) l y p b := by
  let r := watch p k l x y true
  let j := origin (stages k l)
  obtain ⟨h,u,q⟩ := slot p k l x y true
  obtain ⟨_,z,_,m,c⟩ := splitBank (ws:=route p l y) a h u q
  have e : (fun i => edit p k l x y b (i+↑(8*k:Nat)))=change (atTime r k) (pos j k) b := by
    funext i
    simp only [edit,change,atTime,r,frame,
      show i+↑(8*k:Nat)=site k l ↔ i=pos j k by unfold site j pos;omega]
  refine ⟨?_,?_⟩
  · rw [Duplex.point] at z
    exact z
  rw [e]
  exact link s (m.agree _ (fun _ l => if_neg (by unfold j;omega)))
    (by rw [change,if_neg (by unfold j;omega)];exact c) (if_pos rfl)

theorem altered (p : Policy) (a : space false k x) (s : room l y) (b : Bool) :
    let z := edit p k l x y b
    let yes := p b=false ∧ y=0
    let T := time (stages k l)
    (detector.eventually z ↔ yes) ∧
    (∀ r, 8*k+r<T → ¬detector.fires (run z r)) ∧
    (detector.fires (run z (T-8*k)) ↔ yes) := by
  let n := stages k l
  let u := 8*(2+l)
  have t : 8*k+u=8*n := by unfold u n stages;omega
  have eq : pos (origin n) k=src n+2*u := by
    rw [← endPoint];unfold pos u n stages;omega
  have z := (choose p (origin n) a s b).2.arrival
  rw [eq,show src n+2*u-16*(2+l:Int)=src n by unfold u;omega] at z
  have i : site k l=src n+2*u+↑(8*k:Nat) := by rw [← eq];unfold site pos n;omega
  have g : guarded (plain p k l x y true) n := (flag p a s true).2
  have r := residual g t b z.2
  have ans : frame (change (frame (plain p k l x y true) (8*k)) (src n+2*u) b)
      u (src n)=bad y (p b) := z.1
  dsimp only [edit]
  rw [i]
  simpa only [revise,ans,bad,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using r

end Rule30.Two.Duplex.Signed

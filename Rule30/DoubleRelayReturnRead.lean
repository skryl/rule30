import Rule30.DoubleRelayReturnProgram

/-!
A common observer. The rightmost defect before the calibrated
western edge identifies the transfer and final decrement phases.
Its distance gives the sum of the two live registers. The difference
between that sum and the residual X head gives the new Y.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler
open Contact (distance)

def scan (x : Row) (a : Int) (m : Nat) := distance (fun j => x (a+j-20)) m
def reach (x : Row) (m : Nat) := 36+
  Odometer.first (fun i => decide (x (-36-i)≠Balance.ink (-36-i))) m
def inspect (x : Row) (k m : Nat) : Config PC :=
  let d := reach x m
  if d=36 then
    let a := scan x 19 m
    let b := scan x (lane k-1) m
    if a%512=1 then start (a/512) (b/512) else branch (a/512) (b/512)
  else if d%256=48 then drain ((d-48+256)/512)
  else if d%256=63 then branch ((d-63)/512) 0
  else
    let q := Drift.locate x m
    if d%256=62 then
      let r := distance (Drift.shifted x q) m/512
      bump r q ((d-62-256*q)/512-r-1)
    else
      let r := distance (Drift.center x q) m/512
      if q=0 then start r 0 else test r q ((d-64-256*q)/512-r)

variable {x u : Row} {k m r y q p d : Nat}

theorem scanAt (a : Int) (e : x (a+d)=true)
    (b : ∀ i : Nat, i<d → x (a+i)=false) (le : d≤m) : scan x a m=d := by
  apply Contact.find (e:=le)
  · rwa [show a+(20+(d:Int))-20=a+d by omega]
  intro i hi
  rw [show a+(20+(i:Int))-20=a+i by omega]
  exact b _ hi

theorem distanceAt (h : Rightmost x u (-(d:Int))) (s : ∀ j≤ -36, u j=Balance.ink j)
    (a : 36≤d) (b : d≤m) : reach x m=d := by
  let f := fun i : Nat => decide (x (-36-i)≠Balance.ink (-36-i))
  obtain ⟨_,v,w⟩ := Odometer.first_spec f m
  change 36+Odometer.first f m=d
  have l : d-36≤Odometer.first f m := by
    by_cases g : Odometer.first f m<d-36
    · have z := w (by
        change decide (x (-36-Odometer.first f m)≠Balance.ink (-36-Odometer.first f m))=false
        rw [h.2 _ (by omega),s _ (by omega),decide_eq_false (by simp)])
      omega
    omega
  by_cases z : d-36<Odometer.first f m
  · have e : f (d-36)=false := v _ z
    dsimp [f] at e
    rw [show (-36:Int)-↑(d-36:Nat)= -(d:Int) by omega,←s _ (by omega),decide_eq_true h.1] at e
    contradiction
  omega

theorem Down.read (h : Down x p) (k : Nat) (b : gap p≤m) :
    inspect x k m=drain (Drift.charge p) := by
  obtain ⟨u,g,d⟩ := h
  have v := distanceAt d (fun j hj => g j (by omega)) (by unfold gap;omega) b
  simp only [inspect,v,if_neg (by unfold gap;omega : gap p≠36),
    if_pos (by unfold gap;omega : gap p%256=48),
    show (gap p-48+256)/512=Drift.charge p by unfold gap Drift.charge;omega]

theorem Open.positive (h : Open x k r (y+1)) (a : 512*r+1≤m) (b : 512*(y+1)+1≤m)
    (p : Nat) (le : p≤1) :
    inspect (run x p) k m=if p=0 then start r (y+1) else branch r (y+1) := by
  obtain ⟨u,g,d⟩ := h
  have e (j : Int) (hj : -36≤j) : run x p j=run u p j :=
    (d.after p).2 _ (by unfold back;omega)
  have z : reach (run x p) m=36 := by
    let f := fun i : Nat => decide (run x p (-36-i)≠Balance.ink (-36-i))
    have w : f 0=true := by
      change decide (run x p (-36)≠Balance.ink (-36))=true
      rw [e _ (by decide),Drift.before g.main p le];rfl
    have v := Odometer.first_spec f m
    have u : Odometer.first f m=0 := by
      by_cases l : 0<Odometer.first f m
      · have q : f 0=false := v.2.1 0 l
        rw [w] at q
        contradiction
      omega
    exact congrArg (36+·) u
  have v := g.main.front p (by omega)
  have rgt : scan (run x p) 19 m=512*r+1-p := by
    apply scanAt
    · rw [e _ (by omega),show (19:Int)+↑(512*r+1-p:Nat)=Split.line r-p by unfold Split.line;omega]
      exact v.1
    · intro i hi
      rw [e _ (by omega),v.2 _ (by omega) (by unfold Split.line;omega)]
    omega
  have f := g.right.front p (by omega)
  have w : scan (run x p) (lane k-1) m=512*(y+1)+1-p := by
    apply scanAt
    · rw [e _ (by unfold lane;omega),show lane k-1+↑(512*(y+1)+1-p:Nat)=line k (y+1)-p
          by unfold line;omega]
      exact f.1
    · intro i hi
      rw [e _ (by unfold lane;omega),f.2 _ (by omega) (by unfold line;omega)]
    omega
  rw [inspect,z]
  simp only [if_true,rgt,w,show (512*r+1-p)/512=r by omega,
    show (512*(y+1)+1-p)/512=y+1 by omega,show (512*r+1-p)%512=1 ↔ p=0 by omega]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return

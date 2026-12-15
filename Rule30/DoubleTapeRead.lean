import Rule30.DoubleTapeGeometry

/-! On the outward leg the two spatial gaps transfer one unit at a time.
At the junction the old right marker continues moving independently of
the restored front. It supplies a live zero test on the return leg. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

/-- A rightward marker approaching a read ray. Only the old record
and the positive distance to it matter, even after the front resets. -/
private theorem visible {x : Row} {p : Program} {i c : Nat}
    (h : Active p i c (checkpoint x i)) (ne : c≠0) (k b : Nat) (s : Int)
    (lo : 0≤s) (pos : ray c k=s+1818*b) :
    RightGap (run x (820*i+10*k)) (base i+s+↑(10*k:Nat)) b := by
  constructor
  · intro j hj
    have u := h.before ne k (s+j) (by omega) (by omega)
    rw [decide_eq_false (by omega : ¬s+↑j= -1),Bool.and_false,Bool.xor_false,after,
      show base i+(s+↑j)+↑(10*k:Nat)=base i+s+↑(10*k:Nat)+↑j by omega] at u
    rw [u,stock]
    apply bit.same
    unfold ray at pos
    omega
  have u := (h.arrive ne k (by omega)).1
  rw [decide_eq_false (by omega : ¬ray c k= -1),Bool.and_false,after,
    show base i+ray c k+↑(10*k:Nat)=base i+s+↑(10*k:Nat)+1818*b by omega] at u
  exact u

/-- Both gaps are on one physical row. The next observation after a
positive A has A−1 and B+1. -/
theorem outward (a b r : Nat) (le : r≤a) :
    let y := run (launch a b) (7380*r)
    let j := base (9*r)
    LeftGap y j (a-r) ∧ RightGap y (j+2422) (b+r) := by
  have h := ready (tape a) (amount b) (9*r)
  have l (d : Nat) (hd : d≤8460*(a-r)) :
      run (launch a b) (7380*r) (base (9*r)-1-d)=
        (stock 0 (-1-d) ^^ decide (d=8460*(a-r))) := by
    have u := h.2 d
    have v := boundary a (9*r) (by omega) d (by omega)
    rw [show 940*(9*a-9*r)=8460*(a-r) by omega] at v
    rw [clock,v,show 820*(9*r)=7380*r by omega,
      show base (9*r)+(-1-d)=base (9*r)-1-d by omega] at u
    exact u
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d hd
    rw [l d (by omega),decide_eq_false (by omega : ¬d=8460*(a-r)),Bool.xor_false]
  · have v := l (8460*(a-r)) (by omega)
    rw [decide_eq_true rfl,Bool.xor_true,
      show (↑(8460*(a-r):Nat):Int)=8460*↑(a-r:Nat) by omega] at v
    exact v
  rw [increase _ _ _ (by omega)] at h
  have v := visible h (by unfold amount;omega) 0 (b+r) 2422 (by decide)
    (by unfold amount ray;omega)
  rw [show 820*(9*r)+10*0=7380*r by omega,
    show base (9*r)+2422+↑(10*0:Nat)=base (9*r)+2422 by omega] at v
  exact v

/-- The zero of A is read at the junction itself. The same physical
bit determines whether the next Compass profile is the zero profile. -/
theorem turn (a b r : Nat) (le : r≤a) :
    let x := launch a b
    let j := base (9*r)
    let t := 7380*r
    run x t (j-1)=decide (r<a) ∧
    run x t (j+3)=false ∧
    run x (t+820) (j-117)=(!run x t (j-1)) := by
  have h := (outward a b r le).1.test
  have e := (orbit (tape a) (amount b) (9*r)).2.1
  rw [increase _ _ _ (by omega),decide_eq_false (by unfold amount;omega)] at e
  have z := feedback (tape a) (amount b) (9*r)
  dsimp only at z
  rw [e,Bool.false_xor,show 820*(9*r)=7380*r by omega] at z
  rw [show 820*(9*r)=7380*r by omega] at e
  exact ⟨h.trans (decide_eq_decide.mpr (by omega)),e,z⟩

/-- The old marker is still present after the turn. The distance to
the reader loses exactly 1818 sites in every return unit. -/
theorem returning (a b k : Nat) (le : k≤a+b) :
    RightGap (run (launch a b) (date a k)) (reader a k) (a+b-k) := by
  have h := ready (tape a) (amount b) (9*a)
  rw [increase _ _ _ (by omega)] at h
  have v := visible h (by unfold amount;omega) (82+202*k) (a+b-k) 1684 (by decide)
    (by unfold amount ray;omega)
  rw [show 820*(9*a)+10*(82+202*k)=date a k by unfold date;omega,
    show base (9*a)+1684+↑(10*(82+202*k):Nat)=reader a k by
      unfold reader hub base;omega] at v
  exact v

/-- The right gap's flag reaches the old command ray. One ordinary
Rule 30 tick uses it in an XOR. The receiver does not depend on b. -/
theorem write (a b k : Nat) (le : k≤a+b) :
    let x := launch a b
    let t := date a k
    let j := gateSite a k
    let flag := run x t (reader a k)
    flag=decide (k<a+b) ∧
    run x (t+1870) (j-1)=true ∧ run x (t+1870) j=false ∧
    run x (t+1870) (j+1)=flag ∧ run x (t+1871) j=(!flag) := by
  have h := gate (tape a) (amount b) (9*a) (k+1)
    (by rw [increase _ _ _ (by omega)];unfold amount;omega)
  have f : run (launch a b) (date a k) (reader a k)=decide (k<a+b) :=
    (returning a b k le).test.trans (decide_eq_decide.mpr (by omega))
  have e : decide (9*(k+1)+3<count (tape a) (amount b) (9*a))=decide (k<a+b) := by
    apply decide_eq_decide.mpr
    rw [increase _ _ _ (by omega)]
    unfold amount
    omega
  dsimp only at h ⊢
  rw [e,show tape a (9*a)=true from decide_eq_true (by omega),Bool.true_xor,
    show 820*(9*a)+2020*(k+1)+670=date a k+1870 by unfold date;omega,
    show base (9*a)+2020*↑(k+1:Nat)+670=gateSite a k by
      unfold gateSite hub base;omega] at h
  rw [f]
  exact ⟨rfl,h⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape

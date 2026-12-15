import Rule30.DoubleTapeFront

/-!
The returning counter has a local interface independent of the launch.
Any positive magnitude can be shortened to any smaller magnitude by
clearing one cell. The marker handles all higher data, including the
old endpoint that still lies in its path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

def origin (a k : Nat) := hub a + 940 + 2020*k
def cell (a k d : Nat) := reader a k + 1818*d

def clear (x : Row) (j : Int) : Row := fun i => if i=j then false else x i

def changed (a b k d : Nat) :=
  clear (run (launch a b) (date a k)) (cell a k d)

/-- An arriving count and a separate command ray. The lower half below
the command is unrestricted. -/
def Incoming (x : Row) (o : Int) (d : Nat) : Prop :=
  ∃ y, Rightmost (shift x o) y (-1) ∧ Lane .right y 820 (1681+1818*d)

variable {x y : Row} {o : Int} {d : Nat}

theorem Incoming.step (h : Incoming x o d) (i : Nat) (le : i≤d) :
    Incoming (run x (2020*i)) (o+2020*i) (d-i) := by
  obtain ⟨z,edge,head⟩ := h
  have l := (head.right (202*i)).1
  rw [show (10:Nat)*(202*i)=2020*i by omega,
    show (1681:Int)+1818*d-9*↑(202*i:Nat)=1681+1818*↑(d-i:Nat) by omega] at l
  have q := Ruler.front edge (2020*i)
  have moveX : frame (shift x o) (2020*i) = shift (run x (2020*i)) (o+2020*i) := by
    rw [move]
    funext j
    unfold shift frame
    congr 1
    omega
  rw [moveX] at q
  refine ⟨_,q,?_,l.2.1,?_⟩
  · unfold Aligned at *
    rw [show Form.right.phase=90 by rfl]
    omega
  intro j hj
  rw [l.early j hj,stock,stock,bit.same (j:=95+j+11*↑(820:Nat)) (by omega),Bool.false_and,
    Bool.xor_false]

private theorem mark (h : Lane .right y 820 (1681+1818*d)) :
    RightGap y 1684 d := by
  constructor
  · intro i hi
    by_cases lo : (1684:Int)+i<1681+1818*d
    · rw [h.early _ lo,stock]
      exact bit.same (by omega)
    obtain ⟨r,e,lt⟩ : ∃ r : Nat, (1684:Int)+i=1681+1818*d+r ∧ r<3 :=
      ⟨(1684+i-1681-1818*d: Int).toNat,by omega,by omega⟩
    rw [e,h.2.1.1 _ (by change r<5;omega),bit.same (j:=90+r) (by omega)]
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> decide
  rw [show (1684:Int)+1818*d=1681+1818*d+↑(3:Nat) by omega,h.2.1.1 _ (by decide)]
  decide

theorem Incoming.gap (h : Incoming x o d) : RightGap x (o+1684) d := by
  obtain ⟨z,edge,head⟩ := h
  obtain ⟨before,here⟩ := mark head
  constructor
  · intro i hi
    specialize before i hi
    rw [←edge.2 _ (by omega),shift,show (1684:Int)+i+o=o+1684+i by omega] at before
    exact before
  rw [←edge.2 _ (by omega),shift,show (1684:Int)+1818*d+o=o+1684+1818*d by omega] at here
  exact here

theorem Incoming.write (h : Incoming x o d) :
    run x 1870 (o+1869)=true ∧ run x 1870 (o+1870)=false ∧
    run x 1870 (o+1871)=decide (d≠0) ∧ run x 1871 (o+1870)=decide (d=0) := by
  obtain ⟨z,edge,head⟩ := h
  have l := (head.right 187).1
  have p : frame z 1870 (-1)=false ∧ frame z 1870 0=false ∧
      frame z 1870 1=decide (d≠0) := by
    by_cases zero : d=0
    · subst d
      exact ⟨(l.2.1.1 1 (by decide)).trans (by decide),
        (l.2.1.1 2 (by decide)).trans (by decide),
        (l.2.1.1 3 (by decide)).trans (by decide)⟩
    have low (i : Int) (lt : i≤1) :
        frame z 1870 i=stock 2690 i := l.early i (by omega)
    rw [low _ (by decide),low _ (by decide),low _ (by decide),decide_eq_true zero]
    decide
  obtain ⟨a,b,c⟩ := p
  have e := Ruler.front edge 1870
  rw [move] at e
  have r := e.1
  have s := e.2 0 (by decide)
  have t := e.2 1 (by decide)
  rw [shift,frame,show (-1:Int)+o+↑(1870:Nat)=o+1869 by omega,a] at r
  rw [shift,frame,show (0:Int)+o+↑(1870:Nat)=o+1870 by omega,b] at s
  rw [shift,frame,show (1:Int)+o+↑(1870:Nat)=o+1871 by omega,c] at t
  have one : run x 1870 (o+1869)=true := by simpa using r
  refine ⟨one,s,t,?_⟩
  rw [run,Rule30.step,show o+1870-1=o+1869 by omega,
    show o+1870+1=o+1871 by omega,one,s,t]
  by_cases z : d=0 <;> simp [localRule,z]

/-- Any earlier endpoint can be installed without erasing the old one.
This is a write at the current checkpoint, independent of prior history. -/
theorem Incoming.shorten (h : Incoming x o d) {r : Nat} (lt : r<d) :
    let j := o+1684+1818*r
    x j=true ∧ Incoming (clear x j) o r := by
  obtain ⟨z,edge,head⟩ := h
  let p : Int := 1684+1818*r
  have high : z p=true := by
    rw [head.early _ (by unfold p;omega),stock,bit.same (j:=93) (by unfold p;omega)]
    decide
  let w := clear z p
  have eq : Rightmost (shift (clear x (o+1684+1818*r)) o) w (-1) := by
    constructor
    · have e := edge.1
      unfold shift at e
      simpa [w,shift,clear,p,if_neg (by omega : (-1:Int)+o≠o+1684+1818*r),
        if_neg (by omega : (-1:Int)≠1684+1818*r)] using e
    intro i hi
    have e := edge.2 i hi
    unfold shift at e
    simp only [w,shift,clear,p,e,show i+o=o+1684+1818*r ↔ i=1684+1818*r by omega]
  have raw := (edge.2 p (by unfold p;omega)).trans high
  rw [shift,show p+o=o+1684+1818*r by unfold p;omega] at raw
  refine ⟨raw,w,eq,?_,⟨?_,?_⟩,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    unfold w clear p
    rw [head.early _ (by omega),stock,bit.same (j:=90+i) (by omega)]
    have equivalent : (1681:Int)+1818*r+↑i=1684+1818*r ↔ i=3 := by omega
    simp only [equivalent]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  · exact ⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  intro i hi
  rw [show w i=z i from if_neg (by unfold p;omega),head.early i (by omega),
    Bool.false_and,Bool.xor_false]

/-- The natural launch realizes the reusable interface on every
return checkpoint up to and including the first zero. -/
theorem incoming (a b k : Nat) (le : k≤a+b) :
    Incoming (run (launch a b) (date a k)) (origin a k) (a+b-k) := by
  let z := checkpoint (launch a b) (9*a)
  let n := 82+202*k
  have h : Active (tape a) (9*a) (amount b+9*a) z := by
    have h₀ := ready (tape a) (amount b) (9*a)
    rw [increase _ _ _ (by omega)] at h₀
    exact h₀
  have q := h.1.noKick
  rw [form,gap,if_neg (by unfold amount;omega),if_neg (by unfold amount;omega)] at q
  have lane := (q.right n).1
  rw [show (202:Int)*↑(amount b+9*a:Nat)-5-9*n=1681+1818*↑(a+b-k:Nat) by
    unfold amount n;omega] at lane
  have rebase : shift (run (launch a b) (date a k)) (origin a k) = frame z (10*n) := by
    funext j
    rw [shift,show z=checkpoint (launch a b) (9*a) by rfl,after,
      show 820*(9*a)+10*n=date a k by unfold date n;omega,
      show base (9*a)+j+↑(10*n:Nat)=j+origin a k by unfold origin n hub base;omega]
  refine ⟨_,?_,?_,lane.2.1,?_⟩
  · rw [rebase]
    constructor
    · rw [h.retain _ _ (by decide),show tape a (9*a)=true from decide_eq_true (by omega),
        decide_eq_true rfl,Bool.true_and,Bool.xor_true]
      simp
    intro j hi
    rw [h.retain _ _ (by omega),decide_eq_false (by omega : ¬j= -1),Bool.and_false,
      Bool.xor_false]
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  intro i hi
  rw [lane.early i hi,stock,stock,bit.same (j:=95+i+11*↑(820:Nat)) (by unfold n;omega),
    Bool.false_and,Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape

import Rule30.DoubleTapePentFront

/-!
One cell of the next dense command is a physical XOR of the pending
digit and a bit of the transmitted phase. The remaining transmitted
digits reach the reader independently of that freshly written bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

def code (b : Bool) := if b then 328476 else 66332
def codes (b : Bool) := [code b,467330,364618,140453]
def pending (d : Bool) (y : Row) := Rewrite.load d (Dense.load (codes false) y)
def size (r : Offset) (s : State) :=
  [[10,8,10,7,11],[10,9,10,7,10],[10,9,10,7,11]][r.val]![s.val]!
def upper (r : Offset) (s : State) :=
  [[829,137,445,48,1216],[905,445,265,48,704],[445,265,829,48,1216]][r.val]![s.val]!
def act (r : Offset) (d : Bool) (s : State) : State :=
  [[4,3,1,2,0],[1,2,4,0,3],[3,1,0,2,0],[2,4,2,0,3],
    [1,0,4,2,0],[4,2,1,0,3]][2*r.val+d.toNat]![s.val]!

variable {r : Offset} {x y z : Row} {s : State} {d b : Bool} {n : Nat}

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

private theorem protect : (Contact.short (code false)).Safe := by constructor <;> decide +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have e := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at e
  exact Dense.shielded e.1

theorem restored (e : ∀ j< -1, x j=Dense.load (codes false) y j) (a : x (-1)=b) :
    LeftEq x (Dense.load (codes b) y) := by
  apply Contact.restored (q:=code false) (r:=code b)
    (y:=Dense.load [467330,364618,140453] y)
    protect (valid false) (valid b) (by cases b <;> decide) e
  rw [a]
  cases b <;> rfl

theorem pending.pins (d : Bool) (e : Pins x n y) :
    Pins (pending d x) (77+n) (pending d y) := by
  rw [show 77+n=1+(19*(codes false).length+n) by
    rw [show (codes false).length=4 by rfl];omega]
  exact Rewrite.load.pins d (Dense.pins (safe false) e)

theorem pair (l : LeftEq x (pending d y)) : x (-1)=false ∧ x (-2)=d :=
  ⟨l (-1) (by decide),l (-2) (by decide)⟩

theorem write (l : LeftEq x (pending d y)) (u : Has x 0 (width s) (phase r s)) :
    run x 1 (-1)=(d ^^ active s) := by
  have a : x 0=active s :=
    (u 0 ((show ∀ r : State, 0<width r by decide) s)).symm.trans (low r s)
  change (x (-2) ^^ (x (-1) || x 0))=_
  rw [(pair l).1,(pair l).2,a,Bool.false_or]

theorem below (l : LeftEq x (pending d y)) (j : Int) (hi : j< -1) :
    run x 1 j=Dense.load (codes false) y j := by
  have a : Down (fun i => x (i- -2)) (pending d y) := by
    intro i lo
    rw [shift,show i+ -2- -2=i by omega]
    exact l i lo
  have e := Rewrite.preserved (d:=d) (y:=Dense.load (codes false) y) a j hi
  change run (fun i => x (i- -2)) 1 (j+ -2)=_ at e
  rwa [Recurrent.translate,show j+ -2- -2=j by omega] at e

private theorem limits (r : Offset) (s : State) : size r s≤width s ∧ ∀ h : Fin 2,
    agree (size r s) (evolve (join 1 1 0 (join 1 (width s) (phase r s) h.val)) 1)
      (upper r s)=true := by decide +revert +kernel

theorem retained_of_low (l : x (-1)=false) (u : Has x 0 (width s) (phase r s)) :
    Has (run x 1) 0 (size r s) (upper r s) := by
  have a : Has x (-1) 1 0 := by
    intro i hi
    rw [show i=0 by omega,Nat.zero_testBit,show (-1:Int)+↑(0:Nat)= -1 by decide,l]
  let h : Fin 2 := ⟨(x (width s)).toNat,by cases e : x (width s) <;> decide⟩
  have f : Has x (0+↑(width s)) 1 h.val := by
    intro i hi
    rw [show i=0 by omega]
    unfold h
    simp
    cases x (width s) <;> rfl
  exact ((a.append (u.append f)).after (m:=size r s) 1
    (by have := (limits r s).1;omega)).replace (Nat.le_refl _) ((limits r s).2 h)

theorem retained (l : LeftEq x (pending d y)) (u : Has x 0 (width s) (phase r s)) :
    Has (run x 1) 0 (size r s) (upper r s) := retained_of_low (pair l).1 u

private def plan (r : Offset) (d : Bool) (s : State) : Dense.Steps := [
  [(11,"33331"),(13,"13333"),(15,"33331"),(15,"13333")],
  [(10,"13333"),(9,"13333"),(11,"31333"),(12,"13333")],
  [(11,"13333"),(10,"31333"),(10,"31333"),(10,"33313")],
  [(4,"33313"),(5,"13333"),(6,"13333"),(9,"31333")],
  [(10,"13333"),(12,"13333"),(12,"13333"),(10,"13333")],
  [(13,"13333"),(10,"13333"),(10,"31333"),(10,"33313")],
  [(8,"13333"),(8,"13333"),(9,"13333"),(9,"31333")],
  [(9,"13333"),(8,"13333"),(10,"31333"),(9,"31333")],
  [(6,"1131331"),(7,"31333"),(8,"31333"),(10,"31333")],
  [(12,"13333"),(13,"33331"),(11,"13333"),(12,"13333")],
  [(12,"33133"),(13,"13333"),(13,"13333"),(12,"13333")],
  [(11,"31333"),(10,"31333"),(10,"31333"),(10,"33313")],
  [(10,"31333"),(7,"13333"),(8,"31333"),(10,"31333")],
  [(4,"33313"),(5,"13333"),(6,"13333"),(9,"31333")],
  [(10,"33313"),(7,"13333"),(8,"31333"),(10,"31333")],
  [(11,"33133"),(13,"31333"),(14,"13333"),(15,"31333")],
  [(9,"31333"),(8,"13333"),(10,"31333"),(9,"31333")],
  [(10,"31333"),(10,"1133113"),(11,"13333"),(12,"13333")],
  [(6,"1131331"),(7,"31333"),(8,"31333"),(10,"31333")],
  [(11,"31333"),(12,"33331"),(12,"13333"),(12,"13333")],
  [(11,"13333"),(10,"31333"),(10,"31333"),(10,"33313")],
  [(10,"13333"),(7,"13333"),(8,"31333"),(10,"31333")],
  [(11,"33331"),(13,"13333"),(15,"33331"),(15,"13333")],
  [(4,"33313"),(5,"13333"),(6,"13333"),(9,"31333")],
  [(10,"13333"),(12,"13333"),(12,"13333"),(10,"13333")],
  [(9,"13333"),(8,"13333"),(10,"31333"),(9,"31333")],
  [(10,"13333"),(10,"1133113"),(11,"13333"),(12,"13333")],
  [(13,"13333"),(10,"13333"),(10,"31333"),(10,"33313")],
  [(6,"1131331"),(7,"31333"),(8,"31333"),(10,"31333")],
  [(12,"13333"),(13,"33331"),(11,"13333"),(12,"13333")]][10*r.val+5*d.toNat+s.val]!

set_option maxHeartbeats 2000000 in
private theorem checked (r : Offset) (d : Bool) (s : State) :
    Five.check (act r d s) (codes (d ^^ active s)) (plan r d s) (size r s) (upper r s)=true :=
  by decide +revert +kernel

theorem read (l : LeftEq x (pending d y)) (u : Has x 0 (width s) (phase r s))
    (same : ∀ j : Int, j<↑(size r s) → j≠ -1 → z j=run x 1 j)
    (bit : z (-1)=(b ^^ active s)) :
    LeftEq z (Dense.load (codes (b ^^ active s)) y) ∧
      Five.Held (Recurrent.frame z 4) y (act r b s) := by
  have e : LeftEq z (Dense.load (codes (b ^^ active s)) y) := by
    apply restored _ bit
    exact fun j hi => (same j (by omega) (by omega)).trans (below l _ hi)
  have a : Has z 0 (size r s) (upper r s) := by
    intro i hi
    rw [same _ (by omega) (by omega)]
    exact retained l u i hi
  exact ⟨e,Five.run_all (s:=act r b s) (qs:=codes (b ^^ active s)) (ps:=plan r b s)
    (safe _) e a (checked r b s)⟩

theorem toggled (r : Offset) (d : Bool) (s : State) : act r (!d) s≠act r d s := by decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front

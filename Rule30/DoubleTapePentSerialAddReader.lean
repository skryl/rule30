import Rule30.DoubleTapePentFrontTrain
import Rule30.DoubleTapePentSerialAdd

/-!
The second command receiver keeps a digit of the first sum and the
two carry flags in the five traveling packet states. The new low
bit chooses between two six-command readers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Reader
open Two.Feedback Control Routing.Op Rule30.Packet
set_option Elab.async false

def code (b : Bool) := if b then 322225 else 60081
def codes (b : Bool) := [code b,457941,280621,377568,233232,140453]
def pending (d : Bool) (y : Row) := Rewrite.load d (Dense.load (codes false) y)
def answer (b : Bool) (s : State) : State :=
  (if b then [4,2,1,1,1] else [4,2,1,2,2])[s.val]!

variable {x y z : Row} {s : State} {d b : Bool} {n k : Nat}

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

private theorem protect : (Contact.short (code false)).Safe := by constructor <;> decide +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have e := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at e
  exact Dense.shielded e.1

theorem restored (e : ∀ j< -1, x j=Dense.load (codes false) y j) (a : x (-1)=b) :
    LeftEq x (Dense.load (codes b) y) := by
  apply Contact.restored (q:=code false) (r:=code b)
    (y:=Dense.load [457941,280621,377568,233232,140453] y)
    protect (valid false) (valid b) (by cases b <;> decide) e
  rw [a]
  cases b <;> rfl

theorem pending.pins (d : Bool) (e : Pins x n y) :
    Pins (pending d x) (115+n) (pending d y) := by
  rw [show 115+n=1+(19*(codes false).length+n) by
    rw [show (codes false).length=6 by rfl];omega]
  exact Rewrite.load.pins d (Dense.pins (safe false) e)

theorem pair (l : LeftEq x (pending d y)) : x (-1)=false ∧ x (-2)=d :=
  ⟨l (-1) (by decide),l (-2) (by decide)⟩

theorem write (l : LeftEq x (pending d y)) (u : Has x 0 (Front.width s) (Front.phase 0 s)) :
    run x 1 (-1)=(d ^^ Front.active s) := by
  have a : x 0=Front.active s :=
    (u 0 ((show ∀ r : State, 0<Front.width r by decide) s)).symm.trans (Front.low 0 s)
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


private def plan (b : Bool) (s : State) : Dense.Steps := [
  [(13,"13333"),(12,"13333"),(12,"31333"),(11,"13333"),(9,"13333"),(9,"13333")],
  [(8,"13333"),(10,"13333"),(9,"13333"),(12,"13333"),(13,"13333"),(12,"13333")],
  [(11,"13333"),(12,"33331"),(12,"13333"),(14,"31333"),(13,"31333"),(12,"13333")],
  [(6,"13333"),(8,"31333"),(9,"13333"),(12,"13333"),(13,"13333"),(12,"13333")],
  [(9,"13333"),(9,"33331"),(10,"13333"),(10,"13333"),(13,"13333"),(10,"13333")],
  [(11,"13333"),(12,"13333"),(11,"13333"),(12,"13333"),(12,"31333"),(9,"13333")],
  [(10,"13333"),(9,"33331"),(10,"13333"),(10,"13333"),(13,"13333"),(10,"13333")],
  [(10,"13333"),(7,"13333"),(8,"31333"),(9,"13333"),(10,"13333"),(11,"13333")],
  [(7,"13333"),(8,"13333"),(8,"33313"),(9,"13333"),(10,"13333"),(11,"13333")],
  [(13,"13333"),(16,"33133"),(16,"31333"),(18,"13333"),(20,"33133"),(21,"31333")]][5*b.toNat+s.val]!

set_option maxHeartbeats 2000000 in
private theorem checked (b : Bool) (s : State) :
    Five.check (answer b s) (codes b) (plan b s) (Front.size 0 s) (Front.upper 0 s)=true :=
  by decide +revert +kernel

theorem read (l : LeftEq x (pending d y)) (u : Has x 0 (Front.width s) (Front.phase 0 s))
    (same : ∀ j : Int, j<↑(Front.size 0 s) → j≠ -1 → z j=run x 1 j)
    (bit : z (-1)=b) :
    LeftEq z (Dense.load (codes b) y) ∧
      Five.Held (Recurrent.frame z 6) y (answer b s) := by
  have e : LeftEq z (Dense.load (codes b) y) := by
    apply restored _ bit
    exact fun j hi => (same j (by omega) (by omega)).trans (below l _ hi)
  have a : Has z 0 (Front.size 0 s) (Front.upper 0 s) := by
    intro i hi
    rw [same _ (by omega) (by omega)]
    exact Front.retained_of_low (pair l).1 u i hi
  exact ⟨e,Five.run_all (s:=answer b s) (qs:=codes b) (ps:=plan b s)
    (safe _) e a (checked b s)⟩

def cell (k : Nat) (d : Bool) : Front.Cell := ⟨k,0,d⟩
def make (k : Nat) (d : Bool) (y : Row) :=
  Front.source ((Rewrite.spacer (Front.distance k 0)).load (pending d y))

theorem preserve (k : Nat) (d : Bool) (e : Pins x n y) :
    Pins (make k d x) (134+2*Front.distance k 0+n) (make k d y) := by
  rw [show 134+2*Front.distance k 0+n=19+((Rewrite.spacer (Front.distance k 0)).width+(115+n))
    by simp only [Rewrite.spacer];omega]
  exact Front.source.pins (Routing.Op.preserve (Rewrite.safe_gap _) (pending.pins _ e))

theorem transport (a : Five.Held x (make k d y) s) :
    LeftEq ((cell k d).face x) (pending d y) ∧
    Has ((cell k d).face x) 0 (Front.width s) (Front.phase 0 s) :=
  Front.across (n:=k) (r:=0) (y:=pending d y) a

theorem pin (a : Five.Held x (make k d y) s) :
    (cell k d).written x (-1)=(d ^^ Front.active s) :=
  write (transport a).1 (transport a).2

theorem receive (a : Five.Held x (make k d y) s) :
    Five.Held (Recurrent.frame ((cell k d).written x) 6) y (answer (d ^^ Front.active s) s) :=
  (read (transport a).1 (transport a).2 (fun _ _ _ => rfl) (pin a)).2

theorem switched (a : Five.Held x (make k d y) s) :
    Five.Held (Recurrent.frame ((cell k d).edit x) 6) y (answer (!d ^^ Front.active s) s) := by
  have b : (cell k d).edit x (-1)=(!d ^^ Front.active s) := by
    rw [Front.Cell.edit,Recurrent.toggle,if_pos rfl,pin a]
    cases d <;> cases Front.active s <;> rfl
  exact (read (z:=(cell k d).edit x) (transport a).1 (transport a).2
    (fun _ _ h => if_neg h) b).2

theorem spacing (a : Five.Held x (make k d y) s) :
    let z := Recurrent.frame x 1
    z (-2-2*(Front.distance k 0:Int))=d ∧
      ∀ j : Int, -2-2*(Front.distance k 0:Int)<j → j<0 → z j=false := by
  let z := Recurrent.frame x 1
  have l : Down (fun j => z (j+2)) ((Rewrite.spacer (Front.distance k 0)).load (pending d y)) := by
    intro j hi
    rw [shift,show j+ -2+2=j by omega]
    exact (Front.launch (y:=(Rewrite.spacer (Front.distance k 0)).load (pending d y)) a).1 j hi
  have digit := Rewrite.digit (k:=Front.distance k 0) (d:=d)
    (y:=Control.Dense.load (codes false) y) l
  have g := Rewrite.gap (k:=Front.distance k 0) (d:=d)
    (y:=Control.Dense.load (codes false) y) l
  rw [show (-4:Int)-2*(Front.distance k 0:Int)+2= -2-2*(Front.distance k 0:Int) by omega] at digit
  refine ⟨digit,fun j lo hi => ?_⟩
  have e := g (j-2) (by omega) (by omega)
  rwa [Int.sub_add_cancel] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Reader

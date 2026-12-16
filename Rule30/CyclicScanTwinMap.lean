import Rule30.CyclicScanTwinBridge

/-! Any map on two independently editable bits returns both answers to
two independently editable cells of the next station, always at the same tick. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
open Two.Feedback Two.Feedback.Control
set_option Elab.async false

abbrev Update := Bits → Bits
def program (f : Update) (i : Five.State) := place (f (unpack i))
def instructions (f : Update) := Five.Device.map (program f)
def moduleTape (f : Update) (s : Bool) (y : Row) :=
  enter.load (Dense.load (instructions f).tape ((leave s).load y))

theorem cost (f : Update) : (instructions f).tape.length=10 := Five.Device.cost_map _

theorem preserves (f : Update) (s : Bool) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (moduleTape f s x) (232+n) (moduleTape f s y) := by
  have g := Routing.Op.preserve enterSafe
    (Dense.pins (instructions f).safe (Routing.Op.preserve (leaveSafe s) h))
  rw [cost,show enter.width=25 by rfl,show (leave s).width=17 by rfl,
    show 25+(19*10+(17+n))=232+n by omega] at g
  exact g

theorem middle {f : Update} {x y : Row} {a b : Bool}
    (h : Five.Held x (Dense.load (instructions f).tape y) (take (a,b))) :
    Five.Held (after x 130 (-60)) y (place (f (a,b))) := by
  have g := (instructions f).run h
  rw [cost,show (instructions f).action=program f from Five.Device.apply_map _,
    program,restore] at g
  have e : Recurrent.frame x 10=after x 130 (-60) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rwa [e] at g

variable {f : Update} {s a b : Bool} {x y : Row}

theorem simultaneous (l : LeftEq x (moduleTape f s y)) (h : Holds x a b true) :
    LeftEq (after x 157 (-75)) y ∧
    Holds (after x 157 (-75)) (f (a,b)).1 (f (a,b)).2 s := by
  have z := gather (y:=Dense.load (instructions f).tape ((leave s).load y)) l h
  have r := middle (f:=f) (a:=a) (b:=b) z
  have u := scatter (a:=(f (a,b)).1) (b:=(f (a,b)).2) (s:=s) (y:=y) r
  rw [combine,combine] at u
  exact u

theorem both (l : LeftEq x (moduleTape f s y)) (h : Holds x a b true) :
    run x 157 (-65)=(f (a,b)).1 ∧ run x 157 (-69)=(f (a,b)).2 ∧
      run x 157 (-75)=s ∧ run x 157 (-67)=true :=
  (simultaneous l h).2.atCells

theorem replace (l : LeftEq x (moduleTape f s y)) (h : Holds x a b true) (i j : Bool) :
    let z := after (Trio.pins x i j true) 157 (-75)
    LeftEq z y ∧ Holds z (f (i,j)).1 (f (i,j)).2 s := by
  apply simultaneous (f:=f) (s:=s) (y:=y) _ (h.set i j true)
  intro k u
  rw [Trio.pins,edit,edit,edit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact l _ u

end Rule30.CyclicScan.Twin

import Rule30.TwoReachEastResident

/-!
Sixteen single-site predicates of a live two-counter answer and an
independently supplied bit. Each tap is taken during the first of
ten restoring commands. The next program action is unchanged.
-/
namespace Rule30.Two.Reach.East.Gate
open Feedback.Five
open Feedback.Five.Serial (Input words)
open Recurrent (frame translate)
open Packet Plan.Packed Stride
open Duplex (entry stream)
open First.Dense (row)

abbrev Table := Fin 16

def time (g : Table) : Nat :=
  [39,35,29,36,39,38,30,33,37,39,26,38,35,37,38,28][g.val]!

def tap (g : Table) : Nat :=
  [8,15,23,13,9,11,22,18,11,10,28,9,13,12,10,25][g.val]!

def offset (g : Table) : Int := -57+time g+tap g

def index (stop data : Bool) := 2*stop.toNat+data.toNat

def predicate (g : Table) (stop data : Bool) :=
  g.val.testBit (index stop data)

private def plan (g : Table) (stop data : Bool) := Stride.parse ([
  "313333331313333","3333333333333","333131333333133","333313333133313",
  "3133333313333","3133313333333","3331313333333","3333133331333",
  "31333333133","31333133333","33313133333","33331333313",
  "31333333131333","333333333333","33313133333313","33331333313331",
  "313333331313333","3333333333333","333131333333133","333313333133313",
  "31333333133333","31333133333333","33313133333333","33331333313333",
  "313333331313","3333333333","333131333331","3333333333",
  "3133333313133","33333333333","3331313333331","33333333333",
  "3133333333333","3133333333333","333131333333131","333313333133311",
  "313333331313333","3333333333333","333131333333133","333313333133313",
  "3133333313","3133313333","3331313333","3333133331",
  "31333333133333","31333133333333","33313133333333","33331333313333",
  "3133333313333","3133313333333","3331313333333","3333133331333",
  "3133333333333","3133333333333","333131333333131","333313333133311",
  "31333333133333","31333133333333","33313133333333","33331333313333",
  "3133333333","3133333333","3331333333","3333133333"][4*g.val+index stop data]!)

private def input (stop data : Bool) :=
  join 1 57 (Monitor.Front.block data) (packet (entry stop))

theorem near (g : Table) :
    time g≤39 ∧ 7≤offset g+↑(6*time g/13) ∧ offset g+↑(6*time g/13)≤10 := by
  decide +revert +kernel

set_option maxHeartbeats 12000000 in
private theorem valid (g : Table) (b c : Bool) :
    elapsed (plan g b c)=time g ∧
    checkSteps (evolve (input b c) (time g)) (tap g+1)
      65 (input b c) (plan g b c)=true ∧
    (evolve (input b c) (time g)).testBit (tap g)=predicate g b c := by
  decide +revert +kernel

theorem single {x y : Row} {b c : Bool} (h : Held x (slot c y) (entry b)) (g : Table) :
    run x (time g) (offset g)=predicate g b c := by
  have a := Stride.sound ((Monitor.Front.packed h).append h.data) (valid g b c).2.1
  rw [(valid g b c).1] at a
  exact (a (tap g) (by omega)).symm.trans (valid g b c).2.2

theorem observe {s : State} {f : Input} {n : Nat} {stop : Bool}
    (h : eval (words f n) s=entry stop) (a : Input) (g : Table) :
    run (row (stream a f) s) (429*n+time g) (offset g-198*(n:Int))=
      predicate g stop (a n) := by
  have z := (First.Dense.visit (stream a f) s (11*n)).2
  rw [Duplex.control,h] at z
  have v := single (b:=stop) (c:=First.Dense.drop (stream a f) (11*n) 0)
    (y:=First.Dense.tape (First.Dense.drop (First.Dense.drop (stream a f) (11*n)) 1))
    (First.Dense.next z) g
  unfold frame at v
  rwa [translate,← run_add,show 13*(3*(11*n))=429*n by omega,
    show 6*↑(3*(11*n):Nat)=198*(n:Int) by omega,
    show First.Dense.drop (stream a f) (11*n) 0=a n
      by rw [First.Dense.drop,Nat.add_zero,Duplex.front]] at v

theorem source {m : Nat} (p : Ray.Table m) (s : Ray.State m) (a : Input)
    (t : Nat) (g : Table) :
    run (Test.board p s a) (429*Test.count t+time g) (offset g-198*↑(Test.count t))=
      predicate g (Test.halt p s t) (Test.data a t) :=
  observe (Test.answer p s t) a g

theorem equal (b c : Bool) :
    time 9=39 ∧ offset 9= -8 ∧ predicate 9 b c=decide (b=c) := by
  decide +revert +kernel

end Rule30.Two.Reach.East.Gate

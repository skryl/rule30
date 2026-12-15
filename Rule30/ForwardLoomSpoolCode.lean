import Rule30.ForwardLoomSpoolTime

/-! A single width and one common receiver layout per length.
The initial physical board is literally a moving frame of the
earlier board after its actual prefix writes. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word dark)
open Spark.Source (program)
open Ruler (frame)
open Cadence (Window station port miss shifted socket timing retained)
open Fold (period limitTime)

def board (n : Nat) (w : Word) := frame (Fold.board n (older n w)) (offset n w)
def stationAt (n : Nat) (w : Word) := station (limitTime n) (start n w)
def pin (n : Nat) (w : Word) := port (limitTime n) (start n w)
def report (n : Nat) (w : Word) := miss (ticks n w) (stationAt n w)

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    let n := readSize w.length
    List.ofFn fun i : Fin (Fold.extent n) => board n w (site 0+↑i.val)

theorem mounted (n : Nat) (w : Word) :
    board n w=frame (Fold.baseRow n (older n w)) (start n w) := by
  rw [board,Fold.board,←Ruler.add,moved]

theorem blank (n : Nat) (w : Word) (r : Int) (l : site 0+↑(Fold.extent n)≤r) :
    board n w r=false := by
  let q := site 0+↑(Fold.extent n)-1
  have g : ∀j>q,Fold.board n (older n w) j=false := by
    intro j b
    exact Fold.blank n _ _ (by unfold q at b;omega)
  exact (dark g (offset n w)).2 _ (by unfold q;omega)

namespace Past
variable {n : Nat} {w : Word}

theorem opening (p : Past n w) : Window (board n w) (ticks n w) (stationAt n w) := by
  rw [mounted]
  exact shifted (Fold.gate n (older n w)) p.total (multiple n w)

theorem installed (p : Past n w) : code.row w=board n w := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  rw [p.current,recover]
  split
  · rename_i d
    rw [p.opening.armed.1 _ d]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(a-site 0).toNat=a by omega]
  rename_i d
  rw [List.length_ofFn] at d
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem window (p : Past n w) : Window (code.row w) (ticks n w) (stationAt n w) := by
  rw [p.installed];exact p.opening

theorem previous (p : Past n w) :
    code.row w=frame (Fold.code.row (older n w)) (Fold.stamp n (older n w) (steps n w)) := by
  rw [p.installed,Fold.installed n p.positive p.former,board,offset,p.authentic];rfl

theorem geometry (p : Past n w) :
    pin n w+↑(start n w)=159+104*↑(limitTime n) ∧
    report n w+3*start n w=314+209*limitTime n := by
  have g := p.total
  exact ⟨(socket (show start n w≤limitTime n by omega) (multiple n w)).trans
    (Spark.geometry _),timing g (multiple n w)⟩

theorem actual (p : Past n w) :
    run (code.row w) (ticks n w) (pin n w)=Fold.value n (older n w) := by
  rw [p.installed,mounted]
  have g := Fold.sum n p.positive p.former
  exact (retained p.total (multiple n w) (Fold.baseRow n (older n w))).trans
    ((retained g (Fold.multiple n _) _).symm.trans
      (Fold.actual n (older n w) p.former p.positive))

end Past
end Rule30.ForwardLoom.Spool

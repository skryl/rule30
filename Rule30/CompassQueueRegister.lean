import Rule30.CompassQueueHeader

/-!
A fixed finite region of the moving header supplies the program.
It is read before the first subsequent P-tick strobe. No initial
queue data is needed to choose the scale P or header length.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open CTS (Program)
open Tally (stored roll period)
open Ruler (frame)

def panel (p : Program) : Panel := Chime.device (data p)
def install (p : Program) (j : Nat) (w : Word) := (panel p).deck j w
def board (d : Nat) (x : Row) : Panel := Chime.clocked d x
def read (size d : Nat) (x : Row) (j : Nat) := fetch size (stored d 1 x) j

theorem timely (d : Word) : roll d.length 1<(Chime.device d).P := by
  have u : 0<period d.length := (Chime.device d).e.active
  change period d.length*(1+1)-1<period d.length*2^4
  omega

theorem retained (s : Nat) (d : Word) :
    stored d.length 1 ((Chime.device d).stream s)=d := by
  let q := Chime.device d
  have p : q.e.period=period d.length := rfl
  have z := q.e.active
  have f : frame (q.stream s) (roll d.length 1)=q.e.phase (2^q.i*s+2) := by
    rw [Turn.Panel.stream,←Ruler.add,show q.age q.cap=1 by
      rw [Tally.Board.age,Tally.Board.L];omega]
    rw [roll,HeadContact.Train.phase_add,←p,Nat.add_sub_of_le (by omega)]
  change stored d.length 1 (q.stream s)=d
  apply List.ext_getElem
  · simp [stored]
  intro i hi hj
  simp only [stored,List.getElem_ofFn,f]
  rw [q.e.reset _ _ (by change (0:Int)≤↑i+1;omega)]
  change HeadSplit.header d.length (Watched.pack d) (↑i+1)=_
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem hardware (p : Program) (j : Nat) (w : Word) :
    let x := install p j w
    board (data p).length x=panel p ∧
      read p.size (data p).length x j=signals (p.rules (phase p j)) := by
  dsimp only [install,panel,Panel.deck,board,Chime.clocked,read]
  rw [retained]
  exact ⟨rfl,retrieved ..⟩

end Rule30.Rotor.Front.Pair.Compass.Queue

import Rule30.CompassGrowthCounterRacePairTagShiftPayloadView

/-!
The observer shifts in one sample per site per tick. With a
full register, the first command pulse at site 8 loads six bits.
The observer emits one bit on that tick and one per following
tick until the buffer is empty. Parsing uses two latches and
never needs the group index.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
open Tag (view six)

structure Reader where
  left : Bool
  right : Bool
  spare : Tape

def fetch (s : Reader) (f h : Stream) (t : Nat) : Column.Token → Reader
  | .firstRead a =>
    ⟨s.left || f (t+2),s.right || h (t+2),
      view (!a) (sample f t s.left) (sample h t s.right)⟩
  | _ => s

def Reader.pop (s : Reader) : Reader := ⟨s.left,s.right,s.spare.tail⟩
def buffer (z : Row) (X Y : Int) : Nat → Reader
  | 0 => ⟨false,false,[]⟩
  | t+1 => (fetch (buffer z X Y t) (lane z X) (lane z Y) t (tick z t)).pop

def read (z : Row) (X Y : Int) (t : Nat) :=
  (fetch (buffer z X Y t) (lane z X) (lane z Y) t (tick z t)).spare.head?

def entry (f h : Stream) (g : Nat) (w : Tape) : Reader := ⟨closed f g,closed h g,w⟩

variable {n m g t i : Nat} {v : Stream} {b : Bool} {z : Row} {X Y : Int}

theorem bounded (z : Row) (X Y : Int) (t : Nat) : (buffer z X Y t).spare.length≤5 := by
  induction t with
  | zero => simp [buffer]
  | succ t ih =>
    rw [buffer]
    cases tick z t <;> simp [fetch,Reader.pop,six] <;> omega

theorem pulse_group (a : room n m) (v : Stream) (l : Tag.openGroup n m b g) (h : i<11) :
    tick (boardFor n m b v) (11*g+i)=pulse (11*g+i) (tilted n m b (11*g+i)) := by
  apply clock a
  unfold Tag.openGroup Tag.finalGroup at l
  exact l.imp_right (by rw [same_gap a];omega)

theorem between (a : room n m) (v : Stream) (l : Tag.openGroup n m b g)
    (d : 0<i) (h : i<11) (s : Reader) (f k : Stream) :
    fetch s f k (11*g+i) (tick (boardFor n m b v) (11*g+i))=s := by
  rw [pulse_group a v l h,pulse,if_neg (by omega)]
  split <;> rfl

theorem launch (a : ready n m b v) (l : Tag.openGroup n m b g)
    (w : Tape) :
    let z := boardFor n m b v
    let f := lane z (port n m)
    let h := lane z (farPort n m)
    fetch (entry f h g w) f h (11*g) (tick z (11*g))=
      entry f h (g+1) (Tag.wanted n m b v g) := by
  dsimp only
  have k := pulse_group (i:=0) a.1 v l (by decide)
  rw [Nat.add_zero,pulse,if_pos (by omega)] at k
  rw [k,entry,fetch,Bool.not_not,entry,closed,closed,Tag.wanted,
    ←(inputs n m b v).packets,←(outputs a).packets]
  rfl

theorem spill (a : ready n m b v) (l : Tag.openGroup n m b g)
    (d : 0<i) (h : i≤11)
    (e : buffer (boardFor n m b v) (port n m) (farPort n m) (11*g)=
      entry (lane (boardFor n m b v) (port n m)) (lane (boardFor n m b v) (farPort n m)) g []) :
    let z := boardFor n m b v
    buffer z (port n m) (farPort n m) (11*g+i)=
      entry (lane z (port n m)) (lane z (farPort n m)) (g+1)
        ((Tag.wanted n m b v g).drop i) := by
  dsimp only
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      rw [buffer,e,launch a l]
      simp [Reader.pop,entry]
    | succ i =>
      rw [←Nat.add_assoc,buffer,between a.1 v l (by omega) (by omega),ih (by omega) (by omega)]
      simp [Reader.pop,entry,List.drop_drop]

theorem reset (a : ready n m b v) (l : b=true ∨ g≤Tag.finalGroup n m) :
    let z := boardFor n m b v
    buffer z (port n m) (farPort n m) (11*g)=
      entry (lane z (port n m)) (lane z (farPort n m)) g [] := by
  dsimp only
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [Nat.mul_succ,spill a (l.imp_right (by omega)) (by omega) (by omega) (ih (l.imp_right (by omega))),
      List.drop_eq_nil_of_le (by rw [Tag.wanted,six];decide)]

theorem group (a : ready n m b v) (l : Tag.openGroup n m b g) (h : i<11) :
    read (boardFor n m b v) (port n m) (farPort n m) (11*g+i)=
      (Tag.wanted n m b v g)[i]? := by
  have f := reset a (g:=g) (l.imp_right (by omega))
  rw [read]
  by_cases e : i=0
  · rw [e,Nat.add_zero,f,launch a l]
    simp [entry]
    cases Tag.wanted n m b v g <;> rfl
  rw [between a.1 v l (by omega) h,spill a l (by omega) (by omega) f]
  simp [entry]

theorem all_ticks (a : ready n m b v) (l : active n m b t) :
    read (boardFor n m b v) (port n m) (farPort n m) t=
      if t%11<6 then
        (Tag.source (Tag.input n m b v) (6*(t/11)+t%11)).tape.head?
      else none := by
  have e : Tag.openGroup n m b (t/11) := by
    unfold Tag.openGroup Tag.finalGroup
    exact l.imp_right (by rw [same_gap a.1];omega)
  have f := group (i:=t%11) a e (by omega)
  rw [show 11*(t/11)+t%11=t by omega] at f
  rw [f]
  split
  · rename_i h
    exact (Tag.ordinary a.1 v e h).symm
  exact List.getElem?_eq_none (by rw [Tag.wanted,six];omega)

theorem done (a : ready n m false v) :
    tick (boardFor n m false v) (stopTime n m)=.empty ∧
    read (boardFor n m false v) (port n m) (farPort n m) (stopTime n m)=none ∧
    CTS.halted (Tag.source (Tag.input n m false v) (6*Tag.finalGroup n m)) := by
  refine ⟨stops a.1 v,?_,?_⟩
  · rw [read,stops a.1 v,same_gap a.1]
    simp only [fetch]
    have e := reset a (g:=Tag.finalGroup n m) (.inr (Nat.le_refl _))
    rw [Tag.finalGroup] at e
    rw [e];rfl
  change (Tag.state n m false v (Tag.finalGroup n m)).tape=[]
  rw [Tag.empty a.1];rfl

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

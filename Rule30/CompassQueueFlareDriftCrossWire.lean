import Rule30.CompassQueueFlareDriftCrossFinish

/-! The layout uses only the three block lengths. Two raw letters supply the separate Mill pins. Both periodic tails are the same for every choice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Mill.Socket (load lhs rhs pinAt ready output received column deadline)

def stamp (j : Nat) := 50+572*j
def firstBit (r : Nat) (w : Word) := w[2*r+1]?.getD false
def nextBit (r s : Nat) (w : Word) := w[2*r+4*s+3]?.getD false
def pins (r s : Nat) (w : Word) :=
  Mill.Two.endpoints 0 (firstBit r w) (nextBit r s w)
def layout (r s t : Nat) := Grid.compose (Mill.Socket.code (dateAt r s t)) (pins r s)
def board (k : Nat) (a b : Bool) := Mill.Socket.load bare k true a b

theorem extract (r s t : Nat) (a b : Bool) :
    firstBit r (input r s t a b)=a ∧ nextBit r s (input r s t a b)=b := by
  constructor
  · rw [input,List.append_assoc,List.append_assoc,List.append_assoc,firstBit,
      List.getElem?_append_right (by rw [Scan.pairs_length];omega),Scan.pairs_length,
      show 2*r+1-2*r=1 by omega];rfl
  rw [input,List.append_assoc,nextBit,List.getElem?_append_right
    (by simp only [List.length_append,Scan.pairs_length,List.length_cons,List.length_nil];omega),
    show 2*r+4*s+3-(pairs r ++ [true,a] ++ pairs (2*s)).length=1 by
      simp only [List.length_append,Scan.pairs_length,List.length_cons,List.length_nil];omega]
  cases b <;> rfl

theorem wired (r s t : Nat) (a b : Bool) :
    (layout r s t).row (input r s t a b)=board (dateAt r s t) a b := by
  unfold layout
  rw [Grid.comp,pins,(extract r s t a b).1,(extract r s t a b).2,
    Mill.Socket.identified];rfl

theorem literals (k : Nat) (a b : Bool) :
    let x := board k a b
    x (lhs k true)=(!a) ∧ x (rhs k)=(!b) ∧
    board k (!a) b=Copy.flip x (lhs k true) ∧
    board k a (!b)=Copy.flip x (rhs k) := by
  have e := Mill.Socket.literal k 0 a b
  dsimp only at e
  rw [Mill.Socket.identified,Mill.Socket.identified,Mill.Socket.identified] at e
  exact e

theorem extent (r s t : Nat) (w : Word) :
    (layout r s t).left.bits.length=143 ∧ (layout r s t).right.bits.length=143 ∧
    (layout r s t).start w=24+286*↑(dateAt r s t) ∧ ((layout r s t).data w).length=3 :=
  Mill.Socket.extent _ (pins r s w)

def index (w : Word) := (w.length-6)/8
def uniform : Encoding where
  left := Mill.Socket.west
  right := Mill.Socket.east
  start w := (layout (index w) (index w) (index w)).start w
  data w := (layout (index w) (index w) (index w)).data w

theorem fixed (n : Nat) (a b : Bool) :
    uniform.row (input n n n a b)=board (26*n+16) a b := by
  let w := input n n n a b
  have e : index w=n := by unfold index w;rw [size];omega
  have f : uniform.row w=(layout (index w) (index w) (index w)).row w := by
    funext j
    simp only [Encoding.row,uniform,layout,Grid.compose,Mill.Socket.code]
  rw [e] at f
  exact f.trans ((wired n n n a b).trans (by rw [dateAt,show 9*n+10*n+7*n+16=26*n+16 by omega]))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross

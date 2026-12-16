import Rule30.MovingReelDuoSource

/-!
Two successive Bobbin sweeps compare a pair of input bits. Each
operand independently contributes two guards on the first sweep
and one on the second. Equal bits restore all five live residues.
Unequal bits generate five actual 3s, consumed on the second sweep.
-/
namespace Rule30.MovingReel.Weave
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift digits decode tags tail)
open HiddenTile.Ivy.Fifo (Word)

abbrev Cell := Bool × Bool
abbrev Data := List Cell
def width (k : Nat) (c : Cell) := 4+k*c.1.toNat+k*c.2.toNat
def ahead (k : Nat) (c : Cell) := List.replicate (width k c) true
def behind (k : Nat) (c : Cell) := List.replicate (10-width k c) true
def left : Data → Word
  | [] => []
  | c::u => lift (lift (left u)++ahead 1 c)++ahead 2 c
def right : Data → Word
  | [] => []
  | c::u => behind 2 c++lift (behind 1 c++lift (right u))
def input (u : Data) := load (tags (left u)++(Duo.supply false++(tags (right u)++tail)))
def register (b : Bool) (r : Digit) : Tape := if b then Duo.five r else []
def frame (x y : Word) (m : Tape) : State := ⟨0,digits x++(m++digits y)⟩
def fresh (u : Data) (b : Bool) := frame (left u) (right u) (register b 1)
def value (c : Cell) : Digit := if c.1 then (if c.2 then 0 else 3) else (if c.2 then 3 else 1)
def nextLive (c : Cell) (b : Bool) := b && (c.1 == c.2)
def mid (u : Data) (c : Cell) (b : Bool) :=
  frame (lift (left u)++ahead 1 c) (behind 1 c++lift (right u)) (register b (value c))

theorem install (u : Data) : turns (scan 0 (input u)) 2=fresh u true := by
  rw [input,transduction,Bead.transport,count.append,Duo.loadSlots,Bead.transport]
  change pre _ (pre _ (pre _ ⟨0,[]⟩))=_
  simp only [pre,List.append_nil]
  rfl

def bodyAt (k : Nat) (c : Cell) (m : Tape) :=
  digits (ahead k c)++(m++digits (behind k c))

theorem peel (x y : Word) (k : Nat) (c : Cell) {m n : Tape}
    (h : send 0 (bodyAt k c m)=⟨0,n⟩) :
    turn (frame (lift x++ahead k c) (behind k c++lift y) m)=frame x y n := by
  change send 0 (digits _++(m++digits _))=_
  have join (u v : Word) : digits (u++v)=digits u++digits v := by simp [digits]
  rw [join,join,List.append_assoc,←List.append_assoc m,
    ←List.append_assoc (digits (ahead _ _)),←bodyAt,send.append,(decode _).1,
    send.append,h,(decode _).1]
  rfl

theorem write (u : Data) (c : Cell) (b : Bool) :
    turn (fresh (c::u) b)=mid u c b := by
  apply peel _ _ 2 c
  rcases c with ⟨a,d⟩
  cases a <;> cases d <;> cases b <;> rfl

theorem reread (u : Data) (c : Cell) (b : Bool) :
    turn (mid u c b)=fresh u (nextLive c b) := by
  apply peel _ _ 1 c
  rcases c with ⟨a,d⟩
  cases a <;> cases d <;> cases b <;> rfl

theorem pair (u : Data) (c : Cell) (b : Bool) :
    turns (fresh (c::u) b) 2=fresh u (nextLive c b) := by
  rw [turns,turns,turns,write,reread]

def equal (u : Data) := u.all fun c=>c.1==c.2

theorem sweep (u v : Data) (b : Bool) :
    turns (fresh (u++v) b) (2*u.length)=fresh v (b && equal u) := by
  induction u generalizing b with
  | nil => simp [equal,turns]
  | cons c u ih =>
    rw [List.cons_append,List.length_cons,show 2*(u.length+1)=2+2*u.length by omega,
      turns.add,pair,ih]
    simp [nextLive,equal,Bool.and_assoc]

theorem toggles (n : Nat) :
    turns (fresh [] true) n=⟨0,Duo.five (Duo.digit (Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select.spin false n))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,ih];exact Duo.toggle _

theorem outcome (u : Data) : Depth.stops (input u) ↔ equal u=false := by
  have h := sweep u [] true
  rw [List.append_nil,Bool.true_and] at h
  rw [Depth.stops,halt,Depth.drop _ 2,install,Depth.drop _ (2*u.length),h]
  cases equal u
  · exact iff_of_true ⟨0,rfl⟩ rfl
  refine iff_of_false ?_ (by decide)
  rintro ⟨n,g⟩
  rw [toggles] at g
  contradiction

end Rule30.MovingReel.Weave

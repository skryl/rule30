import Rule30.CompassBellCrestTempoFieldCarryCodaEdit

/-! The final eastbound marker keeps its bit indefinitely. In ordinary coordinates
it advances one site every ten ticks. The two outgoing phases have different
raw selector bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def face (x : Row) (k : Nat) := view (run x (43+10*k)) (-22+↑k)
def head (s : Bool) (i : Int) := if i=0 then !s else Compass.bit (93+i)
def Shape (x : Row) (s : Bool) := ∀i : Int,i≤(if s then 1 else 8) → x i=head s i

variable {x : Row} {s : Bool} {k n : Nat} {i : Int}

theorem input (h : Oak.Last x s) (n : Nat) :
    view x (-Rearm.pin n) (Rearm.pin n)=(!s) := by
  rw [view,show -Rearm.pin n+Rearm.pin n=0 by omega,h.2.1]

theorem move (x : Row) (k n t : Nat) (i : Int)
    (l : t≤43+10*k) (p : 201≤Rearm.pin n-65-9*↑k+i) :
    face x k i=frame (Rearm.restore (view x (-Rearm.pin n)) t)
      (43+10*k-t) (Rearm.pin n-65-9*↑k+i) := by
  have e (j : Int) (g : 201≤j) :
      Rearm.restore (view x (-Rearm.pin n)) t j=frame (view x (-Rearm.pin n)) t j :=
    if_neg (by omega)
  rw [Ruler.same e _ _ p,←Ruler.add,Nat.add_sub_of_le l,frame,Fir.view_run,
    view,face,view]
  congr 1
  omega

theorem on (h : Oak.Last x true) (k : Nat) (p : i≤1) : face x k i=head true i := by
  let n := k+i.natAbs+1
  have a := Rearm.lane (h.feed n) (input h n)
  change Lane .right (Rearm.restore (view x (-Rearm.pin n)) 43) 58 (Rearm.stop n+0-3) at a
  rw [Int.add_zero] at a
  rw [move x k n 43 i (by omega) (by unfold Rearm.pin Rearm.stop n;omega),
    show 43+10*k-43=10*k by omega,
    show Rearm.pin n-65-9*↑k+i=Rearm.stop n-3-9*↑k+(3+i) by unfold Rearm.pin;omega]
  have g := (a.right k).1
  by_cases q : i< -3
  · rw [g.early _ (by omega),head,if_neg (by omega),stock]
    exact bit.same (by unfold Rearm.stop;omega)
  have v := g.2.1.1 (3+i).toNat (by change _<5;omega)
  rw [show (↑(3+i).toNat:Int)=3+i by omega] at v
  rw [v]
  rcases show i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 by omega with rfl|rfl|rfl|rfl|rfl <;> decide

theorem off (h : Oak.Last x false) (k : Nat) (p : i≤8) : face x k i=head false i := by
  let n := k+i.natAbs+1
  have g := Rearm.lane (h.feed n) (input h n)
  change Lane .right (Rearm.restore (view x (-Rearm.pin n)) 22) 37 (Rearm.stop n+29-3) at g
  rw [move x k n 22 i (by omega) (by unfold Rearm.pin Rearm.stop n;omega),
    Ash.corridor g (by unfold Rearm.pin;omega),stock,head,
    bit.same (j:=93+i) (by unfold Rearm.pin Rearm.stop;omega)]
  split
  · subst i
    decide
  rfl

theorem steady (h : Oak.Last x s) (k : Nat) : Shape (face x k) s := by
  cases s
  · exact fun _ l => off h k l
  exact fun _ l => on h k l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill

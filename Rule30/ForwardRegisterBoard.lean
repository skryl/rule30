import Rule30.ForwardQuarter
import Rule30.TransitLagGate

/-!
The first n markers address an independently prepared raw payload.
The first payload site is itself the next marker. Congruent visit
numbers agree everywhere before that site, including the gaps.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree)
open ForwardQuarter (period Scale Point visit commute)
open ForwardWall (Through)
open Ruler.Tapped.Flow (Bits Digital word bit_word dial)

structure Board where
  x : Tape
  s : Nat → Nat
  i : Nat
  n : Nat
  m : Nat

namespace Board
def P (b : Board) := period b.i
def W (b : Board) := b.m+2
def u (b : Board) := b.s (b.i+b.n)
def shift (b : Board) (a : Nat) := { b with x := steps b.x a }
def origin (b : Board) (k : Nat) := visit b.x b.P k
def low (b : Board) (y : Tape) : Tape := fun j => y (b.s (b.i+j))
def high (b : Board) (y : Tape) : Tape := fun j => y (b.u+j)
def flow (b : Board) : Bits := fun k => b.low (b.origin k)
def phase (b : Board) (v : Tape) := dial b.flow (word v b.n) b.n
def plant (b : Board) (y w : Tape) : Tape :=
  fun j => if j<b.u then y j else w (j-b.u)
def Stem (b : Board) (y : Tape) (k : Nat) := Through y (b.origin k) (b.u-1)
def Stored (b : Board) (y z : Tape) :=
  Agree b.n (b.low y) (b.low z) ∧ Agree b.W (b.high y) (b.high z)
def Valid (b : Board) := Scale b.s b.x

variable {b : Board} {y z v : Tape} {j k l : Nat}

theorem size (b : Board) (j : Nat) : period (b.i+j)=b.P*2^j := by
  rw [P,period,period,←Nat.add_assoc,Nat.pow_add]

theorem next (b : Board) (k : Nat) : b.origin (k+1)=steps (b.origin k) b.P :=
  ForwardQuarter.visit_next _ _ _

theorem translated (b : Board) (a k : Nat) : (b.shift a).origin k=steps (b.origin k) a :=
  commute b.x a (b.P*k)

theorem Valid.shift (h : b.Valid) (a : Nat) : (b.shift a).Valid := Scale.shift h _

theorem Valid.base (h : b.Valid) : 10≤b.u := (h _).room

theorem Valid.lt (h : b.Valid) (e : j<b.n) : b.s (b.i+j)<b.u :=
  Scale.order h (Nat.add_lt_add_left e b.i)

theorem Valid.marker (h : b.Valid) (j k : Nat) :
    Point (b.origin k) (b.P*2^j) (b.s (b.i+j)) := by
  rw [←size]
  exact (h _).shift _

theorem Valid.digital (h : b.Valid) : Digital b.flow := by
  intro j k
  have a : b.origin (k+2^j)=steps (b.origin k) (b.P*2^j) := by
    rw [origin,origin,visit,visit,Nat.mul_add,steps_add]
  rw [flow,a]
  exact (h.marker j k).flip 0

theorem Valid.select (h : b.Valid) (v : Tape) :
    b.phase v<2^b.n ∧ Agree b.n (b.flow (b.phase v)) v := by
  refine ⟨Ruler.Tapped.Flow.small _ _ _,?_⟩
  intro j hj
  exact (h.digital.reads (word v b.n) b.n j hj).trans (bit_word v hj)

theorem Valid.decode (h : b.Valid) (k : Nat) :
    b.phase (b.flow k)=k%2^b.n :=
  h.digital.inverse _ k _ (fun _ e => (bit_word _ e).symm)

theorem Valid.periodic (h : b.Valid) (k l : Nat) :
    b.Stem (b.origin (k+2^b.n*l)) k := by
  induction l with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];exact fun _ _ => rfl
  | succ l ih =>
    have a := h.marker b.n (k+2^b.n*l)
    have r := h.base
    rw [Nat.mul_succ,←Nat.add_assoc]
    intro j hj
    have e : ∀ t, b.origin (t+2^b.n)=steps (b.origin t) (b.P*2^b.n) := by
      intro t
      rw [origin,origin,visit,visit,Nat.mul_add,steps_add]
    rw [e]
    exact (a.low 0 (show j<b.u by omega)).trans (ih _ hj)

theorem Valid.prefix (h : b.Valid) (k : Nat) :
    b.Stem (b.origin k) (k%2^b.n) := by
  have z := h.periodic (k%2^b.n) (k/2^b.n)
  rwa [Nat.mod_add_div] at z

theorem Valid.same (h : b.Valid) (e : Agree b.n (b.flow k) (b.flow l)) :
    b.Stem (b.origin k) l := by
  have a := (h.digital.prefix_mod _ _ _).mp e
  intro j hj
  rw [h.prefix k j hj,h.prefix l j hj,a]

theorem Stem.next (e : b.Stem y k) : b.Stem (steps y b.P) (k+1) := by
  rw [Stem,b.next]
  exact Through.time e _

theorem Stem.low (e : b.Stem y k) (h : b.Valid) :
    Agree b.n (b.low y) (b.flow k) := fun _ hj => e _ (Nat.le_sub_one_of_lt (h.lt hj))

theorem Stem.plant (e : b.Stem y k) (h : b.Valid) (w : Tape) :
    b.Stem (b.plant y w) k := by
  intro j hj
  have := h.base
  rw [Board.plant,if_pos (show j<b.u by omega)]
  exact e _ hj

theorem Valid.prepare (h : b.Valid) (k : Nat) (w : Tape) :
    b.Stem (b.plant (b.origin k) w) k :=
  Stem.plant (y:=b.origin k) (fun _ _ => rfl) h _

theorem inserted (b : Board) (y w : Tape) : b.high (b.plant y w)=w := by
  funext j
  rw [high,plant,if_neg (show ¬b.u+j<b.u by omega),Nat.add_sub_cancel_left]

theorem Valid.cells (h : b.Valid) (e : Through y z (b.u+b.W-1)) : b.Stored y z := by
  have w : 2≤b.W := by unfold W;omega
  constructor
  · intro j hj
    have := h.lt hj
    exact e _ (show b.s (b.i+j)≤b.u+b.W-1 by omega)
  intro j hj
  exact e _ (show b.u+j≤b.u+b.W-1 by omega)

theorem Stored.symm (e : b.Stored y z) : b.Stored z y :=
  ⟨fun j h => (e.1 j h).symm,fun j h => (e.2 j h).symm⟩

theorem Stored.trans (e : b.Stored y z) (f : b.Stored z v) : b.Stored y v :=
  ⟨fun j h => (e.1 j h).trans (f.1 j h),fun j h => (e.2 j h).trans (f.2 j h)⟩

end Board
end Rule30.ForwardRegister

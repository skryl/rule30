import Rule30.ForwardRegisterClock

/-!
The operation occupies the rest of the period after the return
interval. One fixed cut gives both its load and its write. All n
logical inputs are sampled as raw cells. The first raw payload bit
is toggled by an n-variable test of full degree. The same holds
simultaneously for each input marker and the markers preceding it.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree)
open ForwardWall (Through)

namespace Board
def load (b : Board) (g k : Nat) := steps (b.origin k) g
def write (b : Board) (g : Nat) (y : Tape) := steps y (b.P-g)
def Loaded (b : Board) (g : Nat) (y : Tape) (k : Nat) := Through y (b.load g k) (b.u-1)
def test (b : Board) := Transit.Lag.lookup b.flow b.flow
def code (b : Board) (g : Nat) (v w : Tape) := b.plant (b.load g (b.phase v)) w

variable {b : Board} {g k : Nat} {y : Tape}

theorem Stem.begin (e : b.Stem y k) (g : Nat) : b.Loaded g (steps y g) k :=
  Through.time e _

theorem Loaded.next (e : b.Loaded g y k) : b.Loaded g (steps y b.P) (k+1) := by
  rw [Loaded,load,b.next,ForwardQuarter.commute]
  exact Through.time e _

theorem Loaded.repeat (e : b.Loaded g y k) (j : Nat) :
    b.Loaded g (steps y (b.P*j)) (k+j) := by
  induction j with
  | zero => rwa [Nat.mul_zero,steps,Nat.add_zero]
  | succ j ih => rw [Nat.mul_succ,steps_add];exact ih.next

theorem code_high (b : Board) (g : Nat) (v w : Tape) : b.high (b.code g v w)=w :=
  b.inserted _ _

theorem Valid.code (h : b.Valid) (g : Nat) (v w : Tape) :
    b.Loaded g (b.code g v w) (b.phase v) := by
  intro j hj
  have := h.base
  exact if_pos (show j<b.u by omega)

theorem Valid.odd (h : b.Valid) (j : Nat) :
    Transit.Lag.full j (b.test j) (b.flow 0)=true := Transit.Lag.lookup.odd h.digital h.digital _

theorem Valid.pair (h : b.Valid) {a d j : Nat} (r : a<d) (s : d<j) :
    ∃ y l p z, Transit.Lag.Polar (b.test j) y a d l p z := Transit.Lag.gate (h.odd j) r s

end Board

namespace Clock
variable {b : Board} {g k j : Nat} {y : Tape}

theorem returned (h : Clock b g) (k : Nat) :
    b.Stored (b.load g k) (b.origin k) := h.keep (k:=k) (fun _ _ => rfl)

theorem writing (h : Clock b g) (k : Nat) : b.write g (b.load g k)=b.origin (k+1) := by
  rw [Board.write,Board.load,←steps_add,Nat.add_sub_of_le (Nat.le_of_lt h.order.2),b.next]

theorem written (h : Clock b g) (e : b.Loaded g y k) :
    b.Stem (b.write g y) (k+1) := by
  rw [Board.Stem,←h.writing]
  exact Through.time e _

theorem reload (h : Clock b g) (e : b.Loaded g y k) :
    b.Stored (steps y b.P) (b.write g y) := by
  have a := h.keep (h.written e)
  unfold Board.write at *
  rwa [←steps_add,Nat.sub_add_cancel (Nat.le_of_lt h.order.2)] at a

theorem values (h : Clock b g) (e : b.Loaded g y k) :
    Agree b.n (b.low y) (b.flow k) := by
  intro j hj
  have a : b.low y j=b.low (b.load g k) j := e _ (Nat.le_sub_one_of_lt (h.valid.lt hj))
  exact a.trans ((h.returned k).1 _ hj)

theorem code_low (h : Clock b g) (v w : Tape) : Agree b.n (b.low (b.code g v w)) v :=
  fun j r => (h.values (h.valid.code g v w) j r).trans ((h.valid.select v).2 _ r)

theorem determined (h : Clock b g) (e : b.Loaded g y k) :
    b.code g (b.low y) (b.high y)=y := by
  have p : Agree b.n (b.flow (b.phase (b.low y))) (b.flow k) :=
    fun j r => ((h.valid.select _).2 j r).trans (h.values e j r)
  have r := (h.valid.same p).begin g
  funext j
  by_cases a : j<b.u
  · rw [Board.code,Board.plant,if_pos a]
    exact (r _ (by omega)).trans (e j (by omega)).symm
  rw [Board.code,Board.plant,if_neg a,Board.high,Nat.add_sub_of_le (Nat.le_of_not_gt a)]

theorem change (h : Clock b g) (e : b.Loaded g y k) (r : j≤b.n) :
    b.test j (b.low y)=(b.flow k j ^^ b.flow (k+1) j) := by
  have l : Agree j (b.low y) (b.flow k) := fun i a => h.values e i (by omega)
  rw [Board.test,Transit.Lag.lookup.low _ _ j _ _ l,Transit.Lag.lookup.toggles h.valid.digital h.valid.digital]
  rfl

theorem lower (h : Clock b g) (e : b.Loaded g y k) (r : j<b.n) :
    b.low (b.write g y) j=(b.low y j ^^ b.test j (b.low y)) := by
  rw [h.change e (Nat.le_of_lt r),h.values e j r,(h.written e).low h.valid j r,
    ←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem first (h : Clock b g) (e : b.Loaded g y k) :
    b.write g y b.u=(y b.u ^^ b.test b.n (b.low y)) := by
  have a : b.load g k b.u=b.origin k b.u :=
    (h.returned k).2 0 (by unfold Board.W;omega)
  have f : 0<b.u := Nat.lt_of_lt_of_le (by decide) h.valid.base
  have q := ForwardQuarter.delta (x:=b.load g k) e f (b.P-g)
  change b.write g y b.u=(y b.u ^^ (b.load g k b.u ^^ b.write g (b.load g k) b.u)) at q
  rw [q,h.writing,a,h.change e (Nat.le_refl _)]
  rfl

theorem apply (h : Clock b g) (v w : Tape) :
    b.write g (b.code g v w) b.u=(w 0 ^^ b.test b.n v) := by
  have a := h.code_low v w
  have q : b.code g v w b.u=w 0 := congrFun (b.code_high g v w) 0
  rw [h.first (h.valid.code g v w),q,Board.test,Transit.Lag.lookup.low _ _ _ _ _ a]

end Clock
end Rule30.ForwardRegister

import Rule30.ForwardRegisterCycle

/-!
Exact closed dynamics. After each visit the observed register
suffices for computing the next one. For each lower setting the
entire raw suffix undergoes a bijective unitriangular operation.
In particular there is no need to erase or guess any unobserved
upper continuation when iterating a finite payload.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree Unitriangular)
open ForwardWall (Through)

namespace Board
def action (b : Board) (g : Nat) (v w : Tape) :=
  b.high (b.write g (b.code g v w))

def reverse (b : Board) (g : Nat) (v w : Tape) :=
  b.high (passes (b.plant (b.origin (b.phase v+1)) w) (b.P-g))

def advance (b : Board) := Transit.Lag.advance b.flow

variable {b : Board} {j g k : Nat} {y v w z : Tape}

theorem replant (b : Board) (y : Tape) : b.plant y (b.high y)=y := by
  funext j
  by_cases e : j<b.u
  · exact if_pos e
  rw [plant,if_neg e,high,Nat.add_sub_of_le (Nat.le_of_not_gt e)]

theorem same_plant (b : Board) (e : Through y z (b.u-1)) (w : Tape) :
    b.plant y w=b.plant z w := by
  funext i
  by_cases a : i<b.u
  · rw [plant,plant,if_pos a,if_pos a,e _ (by omega)]
  rw [plant,plant,if_neg a,if_neg a]

theorem Valid.unit (h : b.Valid) (g : Nat) (v : Tape) :
    Unitriangular (b.action g v) := by
  intro w z j e
  have a : Through (b.code g v w) (b.code g v z) (b.u+j-1) := by
    intro i hi
    have := h.base
    unfold Board.code plant
    by_cases r : i<b.u
    · rw [if_pos r,if_pos r]
    rw [if_neg r,if_neg r,e _ (by omega)]
  have l := h.base
  have q := ForwardQuarter.delta a (by omega : 0<b.u+j) (b.P-g)
  have a1 : b.code g v w (b.u+j)=w j := congrFun (b.code_high g v w) j
  have a2 : b.code g v z (b.u+j)=z j := congrFun (b.code_high g v z) j
  unfold action write high
  rw [q,a1,a2]
  simp [Bool.xor_assoc]

theorem Valid.same_action (h : b.Valid) (e : Agree b.n v w) (g : Nat) :
    b.action g v=b.action g w := by
  have a : Agree b.n (b.flow (b.phase v)) (b.flow (b.phase w)) :=
    fun j r => ((h.select _).2 j r).trans ((e j r).trans ((h.select w).2 j r).symm)
  have c := (h.same a).begin g
  funext z
  change Through (b.load g (b.phase v)) (b.load g (b.phase w)) _ at c
  unfold action Board.code
  rw [b.same_plant c]

end Board

namespace Clock
variable {b : Board} {g k : Nat} {y v w : Tape}

theorem recover (h : Clock b g) (v w : Tape) :
    b.reverse g v (b.action g v w)=w := by
  have a := h.written (h.valid.code g v w)
  rw [Board.reverse,Board.action,←b.same_plant a,b.replant,Board.write,
    reverse_cancel,b.code_high]

theorem obtain_all (h : Clock b g) (v w : Tape) :
    b.action g v (b.reverse g v w)=w := by
  let z := b.plant (b.origin (b.phase v+1)) w
  have a : b.Loaded g (passes z (b.P-g)) (b.phase v) := by
    apply ForwardReach.backward (t:=b.P-g)
    rw [cancel]
    change Through z (b.write g (b.load g (b.phase v))) _
    rw [h.writing]
    exact h.valid.prepare _ _
  have t : b.code g v (b.reverse g v w)=passes z (b.P-g) := by
    rw [Board.code,←b.same_plant a]
    exact b.replant _
  rw [Board.action,t,Board.write,cancel]
  exact b.inserted _ _

theorem step (h : Clock b g) (e : b.Loaded g y k) :
    Agree b.n (b.low (b.write g y)) (b.advance (b.low y)) ∧
    b.high (b.write g y)=b.action g (b.low y) (b.high y) := by
  refine ⟨fun _ hi => h.lower e hi,?_⟩
  rw [Board.action,h.determined e]

theorem closed (h : Clock b g) (e : b.Loaded g y k) (l : Agree b.n (b.low y) v)
    (r : Agree b.W (b.high y) w) :
    Agree b.n (b.low (steps y b.P)) (b.advance v) ∧
    Agree b.W (b.high (steps y b.P)) (b.action g v w) := by
  obtain ⟨a,d⟩ := h.step e
  obtain ⟨u,z⟩ := h.reload e
  have c := (Transit.Lag.advance.unit b.flow).preserve l
  have f := (h.valid.unit g v).preserve r
  rw [d,h.valid.same_action l] at z
  exact ⟨fun j r => (u j r).trans ((a j r).trans (c j r)),
    fun j r => (z j r).trans (f j r)⟩

end Clock
end Rule30.ForwardRegister

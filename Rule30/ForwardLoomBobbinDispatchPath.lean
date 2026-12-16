import Rule30.ForwardLoomBobbinDispatchPort

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! The western continuation ends at a receiver. The eastern
continuation at the first marker is immaterial. -/

def setup (T : Nat) (j : Int) : List Op → Row
  | [] => endRow T j
  | g::gs => rewind (face j g) (setup T (j-48) gs) (j-48) 33

structure Ready (T : Nat) (x : Row) (j : Int) (q : Bool) (ops : List Op) : Prop where
  marker : Quad.Glider.Courier.Port x j q
  lower : Below x (setup T j ops) j

variable {T : Nat} {x : Row} {j : Int} {q : Bool} {g : Op} {gs ops : List Op}

theorem prepared (T : Nat) (j : Int) (g : Op) (gs : List Op) :
    At (setup T j (g::gs)) j g ∧ Quad.Glider.Courier.Port (setup T j (g::gs)) j false := by
  constructor
  · intro i hi
    rw [setup,rewind_high _ _ _ _ _ (by omega),face,if_pos (by omega),
      show (j-48+↑i-(j-48)).toNat=i by omega]
  intro i hi
  rw [setup,rewind_high _ _ _ _ _ (by omega),face,if_neg (by omega),
    show (j+↑i-j).toNat=i by omega]

theorem Ready.head (h : Ready T x j q (g::gs)) : At x j g := by
  intro i hi
  rw [h.lower _ (by omega)]
  exact (prepared T j g gs).1 i hi

theorem Ready.step (h : Ready T x j q (g::gs)) :
    Ready T (frame x 33) (j-48) (g.eval q) gs := by
  have e := (h.marker.separate (prepared T j g gs).2 h.lower).mono (k:=j-48) (by omega)
  refine ⟨h.head.execute h.marker,?_⟩
  intro k hk
  exact (e _ hk).trans (rewind_low (face j g) (setup T (j-48) gs) (j-48) 33 k hk)

theorem Ready.follow (pre : List Op) (h : Ready T x j q (pre++ops)) :
    Ready T (frame x (33*pre.length)) (endpoint j pre.length) (result q pre) ops := by
  induction pre generalizing x j q with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Ruler.origin,show endpoint j 0=j by unfold endpoint;omega,Quad.Glider.Courier.result]
    exact h
  | cons f pre ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,show 33*(pre.length+1)=33+33*pre.length by omega,Ruler.add,
      show endpoint j (pre.length+1)=endpoint (j-48) pre.length by unfold endpoint;omega,Quad.Glider.Courier.result]
    exact ih h.step

def contact (n : Nat) := 33*n+31

theorem Ready.arrival (h : Ready T x j q ops) :
    let u := frame x (contact ops.length)
    let p := endpoint j ops.length
    Below u (surface T p) (p+1) ∧ u (p+1)=result q ops := by
  have e := Ready.follow (ops:=[]) ops (by rwa [List.append_nil] : Ready T x j q (ops++[]))
  dsimp only [contact]
  rw [Ruler.add]
  exact land e.marker e.lower

/-- A diagnostic edit of the generated write at tick 32 leaves
the same subsequent instructions and receiver in place. -/
theorem Ready.substitute (h : Ready T x j q (g::gs)) (b : Bool) :
    Ready T (frame (set (frame x 32) (j-1) b) 1) (j-48)
      (g.bias ^^ (g.block || b)) gs := by
  have e : Below (set (frame x 32) (j-1) b) (frame x 32) (j-1) := by
    intro k hk
    rw [Quad.Glider.Courier.set,if_neg (by omega)]
  refine ⟨h.head.substitute h.marker b,?_⟩
  intro k hk
  have a := e.tick k (by omega)
  rw [←Ruler.add] at a
  exact a.trans (h.step.lower k hk)

end Rule30.ForwardLoom.Bobbin.Dispatch

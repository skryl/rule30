import Rule30.Quad.GliderInverse

/-!
An effective finite program encoder. The inverse scan prepares the
lower suffix against a dummy zero input. It is the very same suffix
for both actual inputs. No evaluation of the accumulator is needed
in the encoder. A complete periodic output track follows the program.
-/
namespace Rule30.Quad.Glider.Courier
open Packet Ruler

def face (j : Int) (g : Op) : Row := fun i =>
  if i<j then g.code.testBit (i-(j-48)).toNat else (mark false).testBit (i-j).toNat

def compile (j : Int) : List Op → Row
  | [] => fun i => road 0 (i-j)
  | g::gs => rewind (face j g) (compile (j-48) gs) (j-48) 33

def result (q : Bool) : List Op → Bool
  | [] => q
  | g::gs => result (g.eval q) gs

def endpoint (j : Int) (n : Nat) := j-48*↑n

structure Machine (x : Row) (j : Int) (q : Bool) (ops : List Op) : Prop where
  port : Port x j q
  ready : Below x (compile j ops) j

variable {x : Row} {j : Int} {q : Bool} {g : Op} {gs ops : List Op}

theorem installed (j : Int) (g : Op) (gs : List Op) :
    At (compile j (g::gs)) j g ∧ Port (compile j (g::gs)) j false := by
  constructor
  · intro i hi
    rw [compile,rewind_high _ _ _ _ _ (by omega),face,if_pos (by omega),
      show (j-48+↑i-(j-48)).toNat=i by omega]
  intro i hi
  rw [compile,rewind_high _ _ _ _ _ (by omega),face,if_neg (by omega),
    show (j+↑i-j).toNat=i by omega]

theorem Machine.atHead (h : Machine x j q (g::gs)) : At x j g := by
  intro i hi
  rw [h.ready _ (by omega)]
  exact (installed j g gs).1 i hi

theorem Machine.next (h : Machine x j q (g::gs)) :
    Machine (frame x 33) (j-48) (g.eval q) gs := by
  have e := (h.port.separate (installed j g gs).2 h.ready).mono (k:=j-48) (by omega)
  constructor
  · exact h.atHead.execute h.port
  intro k hk
  exact (e k hk).trans (rewind_low (face j g) (compile (j-48) gs) (j-48) 33 k hk)

theorem Machine.append (pre : List Op) (h : Machine x j q (pre++ops)) :
    Machine (frame x (33*pre.length)) (endpoint j pre.length) (result q pre) ops := by
  induction pre generalizing x j q with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,origin,show endpoint j 0=j by unfold endpoint;omega,result]
    exact h
  | cons f pre ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,show 33*(pre.length+1)=33+33*pre.length by omega,add,
      show endpoint j (pre.length+1)=endpoint (j-48) pre.length by unfold endpoint;omega,
      result]
    exact ih h.next

theorem Machine.finish (h : Machine x j q ops) :
    let y := frame x (33*ops.length)
    let e := endpoint j ops.length
    Track y e 0 ∧ Port y e (result q ops) := by
  have r := Machine.append (ops:=[]) ops (by rwa [List.append_nil] : Machine x j q (ops++[]))
  exact ⟨Track.of_road r.ready,r.port⟩

theorem Machine.output (h : Machine x j q ops) (i : Nat) :
    run x (33*ops.length+424*i) (j+45-15*↑ops.length-138*↑i)=result q ops := by
  have r := (h.finish.1.send h.finish.2 i).2.bit
  rw [←add,frame] at r
  rw [show endpoint j ops.length-562*↑i+45+↑(33*ops.length+424*i:Nat)=
    j+45-15*↑ops.length-138*↑i by unfold endpoint;omega] at r
  exact r

/-- Diagnostic only. A replacement of the literal written at tick
32 changes the operand of the next decision while preserving the
full preparation of every later instruction. -/
theorem Machine.substitute (h : Machine x j q (g::gs)) (w : Bool) :
    Machine (frame (set (frame x 32) (j-1) w) 1) (j-48) (g.bias ^^ (g.block || w)) gs := by
  have e : Below (set (frame x 32) (j-1) w) (frame x 32) (j-1) := by
    intro k hk
    rw [set,if_neg (by omega)]
  refine ⟨h.atHead.substitute h.port w,?_⟩
  intro k hk
  have a := e.tick k (by omega)
  rw [←add] at a
  exact a.trans (h.next.ready k hk)

end Rule30.Quad.Glider.Courier

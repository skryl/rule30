import Rule30.DoubleTapeSocketEpoch

/-! A unit transfer into two freely chosen raw storage cells. The
geometric zero decrements the signed operand from one to zero. On
the very same tick its neighbor receives one unit modulo four.
Every positive countdown phase leaves both intact at this tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer Loaded paired prepared branchWord stockWord gateWord Strip trail second rawPair)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def value (x : Row) := rawPair (x 183) (x 182)

def start (x : Row) : Row := fun j =>
  if j<184 then x j else paired false false true true false j

variable {x : Row} {n : Nat} {a b : Bool}

theorem start.ready (x : Row) : Direction.Pair (start x) false false true true false := by
  have h := paired.install false false true true false
  exact ⟨h.1,fun _ hi => (if_neg (by omega)).trans (h.2.1 _ hi),
    fun _ hi => (if_neg (by omega)).trans (h.2.2 _ hi)⟩

private def input (a b : Bool) := 4*branchWord false false true true false+2*b.toNat+a.toNat

private theorem zero (h : Direction.Pair x false false true true false) :
    frame x 58 182=x 182 ∧ frame x 58 183=x 183 := by
  have table (a b : Bool) :
      let w := evolve (input a b ||| (stockWord <<< 19)) 58
      w.testBit 0=a ∧ w.testBit 1=b := by decide +revert +kernel
  have w := h.wide rfl rfl
  exact ⟨(w.slice 58 0 (by decide) (by decide)).trans (table _ _).1,
    (w.slice 58 1 (by decide) (by decide)).trans (table _ _).2⟩

private theorem runTrail {v : Nat} (h : Strip x 19 v) (k : Nat) :
    Strip (frame x (101*k)) 19 (trail v k) := by
  induction k generalizing v x with
  | zero => rw [Nat.mul_zero,Ruler.origin,trail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,trail]
    exact ih h.chunk

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem before (h : Direction.Pair x false false true true false) :
    frame x 5968 182=x 182 ∧ frame x 5968 183=x 183 := by
  have table (a b : Bool) :
      let w := evolve (trail (input a b) 59 ||| (stockWord <<< 19)) 9
      w.testBit 0=a ∧ w.testBit 1=b := by cases a <;> cases b <;> decide +kernel
  have w := runTrail (h.wide rfl rfl) 59
  rw [show 5968=101*59+9 by decide,add]
  exact ⟨(w.slice 9 0 (by decide) (by decide)).trans (table _ _).1,
    (w.slice 9 1 (by decide) (by decide)).trans (table _ _).2⟩

theorem trace (h : Timer x n false true false) (t : Nat) (ht : t<129280*n+5910)
    (j : Int) (lo : 182≤j) (hi : j<201) :
    frame x t j=frame (start x) (58+t) j := by
  let y := frame (start x) 58
  let z : Row := fun i => if i<182 then x i else y i
  have top (i : Int) (hi : 184≤i) : y i=prepared false true false i :=
    Ruler.same (a:=184) (fun _ h => if_neg (by omega)) 58 i hi
  have high (i : Int) (hi : 182≤i) : z i=y i := if_neg (by omega)
  have shifted (i : Int) (hi : -1≤i) :
      shift z 201 i=shift (prepared false true false) 201 i := by
    rw [shift,shift,high _ (by omega),top _ (by omega)]
  have edge := prepared.edge false true false
  have q : Rightmost (shift z 201) (stock 820) (-1) :=
    ⟨by rw [shifted _ (by decide)];exact edge.1,
      fun i hi => (shifted i (by omega)).trans (edge.2 _ hi)⟩
  have eq (i : Int) (hi : i<201) : x i=z i := by
    by_cases low : i<182
    · exact (if_pos low).symm
    rw [high _ (by omega)]
    by_cases large : 184≤i
    · exact (h.2 i large hi).trans (top i large).symm
    obtain ⟨a,b⟩ := zero (start.ready x)
    rcases (show i=182 ∨ i=183 by omega) with rfl|rfl
    · exact (a.trans (if_pos (by decide))).symm
    exact (b.trans (if_pos (by decide))).symm
  rw [Ruler.add]
  exact (h.1.sameLower q eq t (by unfold Direction.count;omega) j hi).trans
    (Ruler.same high t j lo)

theorem reset (h : Timer x n false true false) :
    frame x 5910 182=x 182 ∧ frame x 5910 183=x 183 := by
  have eq (j : Int) (lo : 182≤j) (hi : j<184) :
      frame x 5910 j=frame (start x) 5968 j := by
    rw [show 5910=5909+1 by decide,show 5968=58+5909+1 by decide,
      Ruler.add,Ruler.add,tick,tick,
      trace h _ (by omega) _ (by omega) (by omega),
      trace h _ (by omega) _ (by omega) (by omega),
      trace h _ (by omega) _ (by omega) (by omega)]
  obtain ⟨a,b⟩ := before (start.ready x)
  exact ⟨(eq _ (by decide) (by decide)).trans (a.trans (if_pos (by decide))),
    (eq _ (by decide) (by decide)).trans (b.trans (if_pos (by decide)))⟩

theorem next (h : Timer x (n+1) false true false) :
    value (frame x 129280)=(value x+3)%4 := by
  have e (j : Int) (lo : 182≤j) (hi : j<184) :
      frame x 129280 j=frame (Direction.cycle (start x) 8) 58 j := by
    rw [trace h _ (by omega) _ lo (by omega),Direction.cycle,←Ruler.add]
  obtain ⟨p,b,a⟩ := (start.ready x).eight
  obtain ⟨x0,x1⟩ := zero p
  have calcStep (a b : Bool) : rawPair (!b) (a ^^ (b ^^ Direction.polarity false false true true false))=
      (rawPair b a+3)%4 := by decide +revert +kernel
  rw [value,e _ (by decide) (by decide),e _ (by decide) (by decide),x0,x1,a,b,calcStep]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer

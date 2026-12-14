import Rule30.Quad.GliderRhythmStep

/-!
A moving pair carries its first bit through any even number of
zeros. At its last tick it adds that bit to the stored operand.
Two guard rays keep the unused operand hidden from everything
lower until that tick.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Ruler
open Courier (Below rewind)

variable {x y : Row} {j : Int} {n t : Nat} {q b : Bool}

/-- The relevant dependency across a cut consists of one bit
and the OR of that bit with the bit above it. -/
def Twin (x y : Row) (j : Int) :=
  x j=y j ∧ (x j || x (j+1))=(y j || y (j+1))

theorem sameLow (a : Below x y j)
    (p : ∀ i<t, Twin (frame x i) (frame y i) j) :
    Below (frame x t) (frame y t) j := by
  induction t with
  | zero => rwa [origin,origin]
  | succ t ih =>
    have z := ih (fun i hi => p _ (by omega))
    have e := p t (by omega)
    rw [add,add]
    intro i hi
    by_cases h : i=j-1
    · rw [Courier.tick,Courier.tick,localRule,localRule,z _ hi,
        show i+1=j by omega,show i+2=j+1 by omega,e.2]
    exact (z.next e.1).tick i (by omega)

theorem Port.pair (h : Port x j q) : x j=q ∧ x (j+1)=true := by
  refine ⟨h.bit,?_⟩
  cases q with
  | false =>
    have a := h 0 (by decide) 1 (by decide)
    rw [origin,Int.natCast_one] at a
    exact a.symm.trans (by decide +kernel)
  | true => exact (h 1 (by decide)).symm

structure Gap (x : Row) (j : Int) (t : Nat) (q b : Bool) : Prop where
  bit : x j=b
  openPath : ∀ i,j<i → i<j+2*↑t → x i=false
  first : x (j+2*↑t)=q
  second : x (j+2*↑t+1)=true

theorem Gap.here (h : Gap x j (t+1) q b) : x (j+1)=false :=
  h.openPath _ (by omega) (by omega)

theorem Gap.tick (h : Gap x j (t+2) q b) : Gap (frame x 1) j (t+1) q b := by
  have m := h.openPath
  constructor
  · rw [Courier.tick,h.bit,m _ (by omega) (by omega),m _ (by omega) (by omega)]
    simp [localRule]
  · intro i lo hi
    rw [Courier.tick,m _ lo (by omega),m _ (by omega) (by omega),m _ (by omega) (by omega)]
    rfl
  · rw [Courier.tick,m _ (by omega) (by omega),m _ (by omega) (by omega),
      show j+2*↑(t+1:Nat)+2=j+2*↑(t+2:Nat) by omega,h.first]
    simp [localRule]
  rw [Courier.tick,m _ (by omega) (by omega),show j+2*↑(t+1:Nat)+1+2=j+2*↑(t+2:Nat)+1
    by omega,h.second]
  simp [localRule]

theorem Gap.finish (h : Gap x j (t+1) q b) :
    frame x (t+1) j=(b ^^ q) ∧ frame x (t+1) (j+1)=true := by
  induction t generalizing x with
  | zero =>
    have a := h.first
    have e := h.second
    rw [show j+2*↑(0+1:Nat)=j+2 by omega] at a e
    rw [Courier.tick,Courier.tick,h.bit,h.here,a,show j+1+2=j+2+1 by omega,e]
    simp [localRule]
  | succ t ih =>
    rw [show t+1+1=1+(t+1) by omega,add]
    exact ih h.tick

theorem Gap.wait (h : Gap x j (t+1) q b) (i : Nat) (hi : i<t+1) :
    frame x i j=b ∧ frame x i (j+1)=false := by
  induction i generalizing t x with
  | zero => rw [origin];exact ⟨h.bit,h.here⟩
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.add_comm,add]
      exact ih h.tick (by omega)

def Guard (x : Row) (j : Int) (b : Bool) (t : Nat) :=
  x (j-2)=decide (t%2=1) ∧ x (j-1)=(!(b && decide (t%2=1)))

theorem Guard.move (h : Guard x j b t) (a : x j=b) (c : x (j+1)=false) :
    Guard (frame x 1) j b (t+1) := by
  unfold Guard
  rw [Courier.tick,Courier.tick,h.1,h.2,show j-2+1=j-1 by omega,show j-2+2=j by omega,
    show j-1+1=j by omega,show j-1+2=j+1 by omega,a,c,h.2]
  rcases (show t%2=0 ∨ t%2=1 by omega) with even|odd
  · rw [even,show (t+1)%2=1 by omega]
    cases b <;> decide
  rw [odd,show (t+1)%2=0 by omega]
  cases b <;> decide

theorem Guard.merge (h : Guard x j b t) (e : Guard y j q t) : Twin x y (j-2) := by
  rw [Twin,show j-2+1=j-1 by omega,h.1,h.2,e.1,e.2]
  cases decide (t%2=1) <;> simp

theorem Gap.protect (h : Gap x j (t+1) q b) (p : Guard x j b 0) (i : Nat) (hi : i≤t+1) :
    Guard (frame x i) j b i := by
  induction i with
  | zero => rwa [origin]
  | succ i ih =>
    rw [add]
    exact (ih (by omega)).move (h.wait i hi).1 (h.wait i hi).2

end Rule30.Quad.Glider.Rhythm

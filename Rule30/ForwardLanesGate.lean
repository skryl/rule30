import Rule30.ForwardLanesSignal

/-!
The first command enters on every visit. Its destination is the
same physical ray which gates the other track. On each reload the
gate reverses. These statements also hold when the receiver records
are independently initialized.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardBroadcast (Line)
open ForwardWall (Through flipSite earlier)

def control (b : Block) (x : Tape) := word b (first b) x
def record (b : Block) (x : Tape) := word b (!first b) x
def lock (b : Block) (x : Tape) := guard b (!first b) x
def bias (b : Block) := phase (first b) (arrival b (first b))

variable {b : Block} {v : Frame} {x : Tape} {p : Bool}

theorem clear_base (h : Line v b) (p : Bool) : guard b p b.base=false := by
  rw [guard,←(shape h p).2.1]
  exact (present h _ _).2

theorem clear_main (h : Line v b) (a : Through x b.base b.d) :
    guard b (first b) x=false := by
  rw [←clear_base h (first b),guard,guard,main_site,Nat.add_sub_cancel]
  exact a.time _ _ (Nat.le_refl _)

theorem control_base (h : Line v b) : control b b.base=bias b := by
  rw [control,word,←(shape h (first b)).1]
  exact (present h _ _).1

theorem toggle (h : Active b) (a : Through x b.base b.d) :
    ForwardCarry.Difference (steps x b.period) x ⟨b.d⟩ := by
  have f := ForwardCarry.difference_xor (g:=⟨b.d⟩) a b.period
  have i : steps b.base b.period (b.d+1)=(!b.base (b.d+1)) := h.circuit.invert
  change steps x b.period (b.d+1)=
    (x (b.d+1) ^^ (b.base (b.d+1) ^^ steps b.base b.period (b.d+1))) at f
  refine ⟨fun j e => (h.circuit.refresh a j e).trans (a j e).symm,?_⟩
  rw [i] at f
  simpa using f

theorem control_next (h : Active b) (a : Through x b.base b.d) :
    control b (steps x b.period)=(!control b x) := by
  rw [control,control,word,word,main_site]
  exact ((toggle h a).time _).bit

theorem lock_next (h : Active b) (a : Through x b.base b.d) :
    lock b (steps x b.period)=(!lock b x) := by
  rw [lock,lock,guard,guard,other_site,show b.d+2-1=b.d+1 by omega]
  exact ((toggle h a).time _).bit

theorem lock_control (h : Line v b) (a : Through x b.base b.d) :
    lock b x=(control b x ^^ bias b) := by
  have c := ForwardCarry.difference_xor (g:=⟨b.d⟩) a (arrival b (first b))
  have d := ForwardCarry.difference_xor (g:=⟨b.d⟩) a (prior b (!first b))
  have c0 := control_base h
  have d0 := clear_base h (!first b)
  rw [control,word,main_site] at c0
  rw [guard,other_site,show b.d+2-1=b.d+1 by omega] at d0
  simp only [ForwardCarry.Gate.site,c0,d0] at c d
  rw [control,word,main_site,lock,guard,other_site,show b.d+2-1=b.d+1 by omega,c,d]
  simp [Bool.xor_assoc]

theorem gate_next (h : Line v b) (a : Through x b.base b.d) :
    lock b (steps x b.period)=(control b x ^^ !bias b) := by
  rw [lock_next h.active a,lock_control h a,Bool.xor_not]

theorem alternating (h : Line v b) (k : Nat) :
    lock b (b.visits b.base k)=decide (k%2=1) := by
  induction k with
  | zero =>
    rw [Block.visits,Place.visit,Nat.mul_zero,steps]
    exact clear_base h _
  | succ k ih =>
    rw [show b.visits b.base (k+1)=steps (b.visits b.base k) b.period from
      b.slot.advance b.base k,lock_next (x:=b.visits b.base k) h.active
        (h.active.circuit.retain (fun _ _ => rfl) k),ih]
    by_cases g : k%2=1
    · simp [g,show ¬(k+1)%2=1 by omega]
    simp [g,show (k+1)%2=1 by omega]

def nextWait (b : Block) := b.period+prior b (!first b)-arrival b (first b)

/-- Starting at the first write, reverse only that new bit. The gate
at the next visit reverses, even if other payload values differ. -/
theorem change_gate (h : Line v b) (x : Tape) :
    let w := steps x (arrival b (first b))
    let r := b.d+1
    let y := steps w (nextWait b)
    let z := steps (flipSite w r) (nextWait b)
    y r=lock b (steps x b.period) ∧ z r=(!y r) := by
  let w := steps x (arrival b (first b))
  have p := earlier w (show b.d<b.d+1 by omega)
  have g : ForwardCarry.Difference (flipSite w (b.d+1)) w ⟨b.d⟩ :=
    ⟨p,by simp [ForwardCarry.Gate.site,flipSite]⟩
  have f : arrival b (first b)<b.period := by
    have := h.active.span
    unfold arrival Block.period
    cases first b <;> simp [offset] <;> (try split) <;> omega
  dsimp only
  refine ⟨?_,(g.time _).bit⟩
  rw [←steps_add,nextWait,Nat.add_sub_of_le (by omega),steps_add,lock,guard,
    other_site,show b.d+2-1=b.d+1 by omega]

end Rule30.ForwardLanes

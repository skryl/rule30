import Rule30.DoubleTapeProbePrefix

/-! Every iteration has its own live exterior sample. The lower
controller contains only operands, commanded widths and identical
probe cards. A joint wrap inhibits sampling for one iteration. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Stream
open Routing.Op
set_option Elab.async false

abbrev Series := Nat → Registers
def period (m : Nat) (r : Registers) := delay m+404+r.period
def make (m : Nat) (r : Registers) (y : Row) := guard m (Probe.make (r.make y))
def build (m : Nat) (p : Series) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => make m (p i) (build m p (i+1) n)
def tape (m : Nat) (p : Series) (i : Nat) : Row := fun j => build m p i (-j).toNat j
def clock (m : Nat) (p : Series) : Nat → Nat
  | 0 => 0
  | i+1 => clock m p i + period m (p i)
def reset (x : Row) := !x (-2)
def measure (m : Nat) (x : Row) := run x (delay m+11) 11
def contact (m : Nat) (x : Row) := run x (delay m+404)
def wrap (m : Nat) (r : Registers) (x : Row) := r.flag (contact m x)
def Node (m : Nat) (p : Series) (i : Nat) (x : Row) (q : Bool) :=
  Down x (tape m p i) ∧ Mode x (closed q)

structure Turn (m : Nat) (r : Registers) (x : Row) (q : Bool) : Prop where
  gate : Mode (run x (delay m)) (state q)
  sampled : measure m x=(!q && sense (run x (delay m)))
  arithmetic : r.Trace (contact m x) (measure m x)
  result : wrap m r x=(measure m x && decide (r.a.value=0) && decide (r.b.value=0))
  signal : reset (run x (period m r))=wrap m r x

variable {m i j k n t : Nat} {x y : Row} {p : Series} {r : Registers} {q : Bool}

theorem period.pos (m : Nat) (r : Registers) : 0<period m r := by unfold period;omega

theorem make.pins (m : Nat) (r : Registers) (a : Pins x k y) :
    Pins (make m r x) (period m r+k) (make m r y) := by
  rw [period,show delay m+404+r.period+k=delay m+(404+(r.period+k)) by omega]
  exact guard.pins _ (Probe.make.pins (Registers.make.pins _ a))

theorem built (m : Nat) (p : Series) (i : Nat) (hj : k≤j) (hn : k≤n) :
    Pins (build m p i j) k (build m p i n) := by
  induction k generalizing j n i with
  | zero => intro z lo hi;omega
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        rw [build,build]
        exact fun z lo hi => make.pins m (p i)
          (ih (i+1) (by omega : k≤j) (by omega : k≤n)) z
          (by have := period.pos m (p i);omega) hi

theorem tape.pins (m : Nat) (p : Series) (i n : Nat) :
    Pins (tape m p i) n (build m p i n) :=
  fun j lo hi => built m p i (Nat.le_refl (-j).toNat) (by omega) j (by omega) hi

theorem supply (m : Nat) (p : Series) (i : Nat) :
    LeftEq (tape m p i) (make m (p i) (tape m p (i+1))) := by
  intro j hi
  let n := (-j).toNat
  have e := tape.pins m p i (n+1) j (by unfold n;omega) hi
  rw [build] at e
  exact e.trans (make.pins _ _ (tape.pins m p (i+1) n) j (by unfold n;omega) hi).symm

theorem Node.prepared (h : Node m p i x q) :
    Down x (guard m (Probe.make ((p i).make (tape m p (i+1))))) :=
  LeftEq.trans h.1 (supply m p i)

theorem Node.here (h : Node m p i x q) : Safe.Here (3*m) x (closed q) :=
  ⟨guard.mark h.prepared,h.2⟩

theorem Node.read (h : Node m p i x q) : reset x=q := by
  have v : x (-2)=(raw (closed q)).testBit 0 := h.2.now 0 (by unfold width;omega)
  rw [reset,v]
  cases q <;> decide

theorem Node.step (h : Node m p i x q) :
    Turn m (p i) x q ∧ Node m p (i+1) (run x (period m (p i))) (wrap m (p i) x) := by
  obtain ⟨a,b⟩ := guard.send h.prepared h.2
  obtain ⟨l,g⟩ := Probe.send a b
  rw [←run_add] at l g
  change Mode (contact m x) (state (sample (run x (delay m)))) at g
  have e : sample (run x (delay m))=measure m x := by rw [measure,run_add];rfl
  rw [e] at g
  obtain ⟨f,v⟩ := Registers.send (r:=p i) l g
  have next : Node m p (i+1) (run x (period m (p i))) (wrap m (p i) x) := by
    rw [period,run_add]
    exact ⟨v,f.output⟩
  exact ⟨⟨b,e.symm.trans (branch b),f,f.result,next.read⟩,next⟩

theorem Node.advance (h : Node m p 0 x q) (i : Nat) :
    Node m p i (run x (clock m p i)) (reset (run x (clock m p i))) := by
  induction i with
  | zero => rw [clock,run,h.read];exact h
  | succ i ih =>
    rw [clock,run_add,ih.step.2.read]
    exact ih.step.2

theorem Node.feedback (h : Node m p 0 x q) (i : Nat) :
    let z := run x (clock m p i)
    Turn m (p i) z (reset z) ∧
    reset (run x (clock m p (i+1)))=
      (!reset z && sense (run z (delay m)) &&
        decide ((p i).a.value=0) && decide ((p i).b.value=0)) := by
  have a := (h.advance i).step.1
  dsimp only
  rw [clock,run_add,a.signal,a.result,a.sampled]
  exact ⟨a,rfl⟩

theorem Node.opening (h : Node m p 0 x q) (i : Nat) :
    ∃ j, i≤j ∧ j≤i+1 ∧ Node m p j (run x (clock m p j)) false := by
  cases e : reset (run x (clock m p i))
  · exact ⟨i,by omega,by omega,e ▸ h.advance i⟩
  have z := (h.feedback i).2
  rw [e,Bool.not_true,Bool.false_and,Bool.false_and,Bool.false_and] at z
  exact ⟨i+1,by omega,by omega,z ▸ h.advance (i+1)⟩

theorem repeated (m : Nat) (h : ∀ j, i≤j → p (j+k)=p j) :
    tape m p (i+k)=tape m p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build m p (j+k) n=build m p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem later (m : Nat) (p : Series) (i k : Nat) : clock m p i+k≤clock m p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,clock]
    have := period.pos m (p (i+k))
    omega

theorem Node.periodic (h : Node m p 0 (run x t) q) (pos : 0<k)
    (e : ∀ j, i≤j → p (j+k)=p j) : Pulse.eventuallyRepeats x := by
  have l := later m p i k
  apply Pulse.half_period (t+clock m p (i+k)) (t+clock m p i)
    (clock m p (i+k)-clock m p i) (-2-↑t-↑(clock m p (i+k))) (by omega)
  intro j hi
  let r := j+t+clock m p (i+k)+2
  have neg : r<0 := by unfold r;omega
  have a := (h.advance (i+k)).1 r neg
  have b := (h.advance i).1 r neg
  rw [repeated _ e,shift,←run_add] at a
  rw [shift,←run_add] at b
  rw [Ruler.frame,Ruler.frame,
    show j+↑(clock m p (i+k)-clock m p i:Nat)+↑(t+clock m p i:Nat)=r+ -2 by
      unfold r;omega,
    show j+↑(t+clock m p (i+k):Nat)=r+ -2 by unfold r;omega]
  exact a.trans b.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Stream

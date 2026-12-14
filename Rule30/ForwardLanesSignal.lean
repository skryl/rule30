import Rule30.ForwardLanesPlans

/-!
Two tracks of the moving front have a permanently low guard. Along
either track the leading difference from one isolated edit travels
at two rays per tick. No assertions about trailing differences are
needed. At the last tick a receiver may block that difference.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardBroadcast (Line)
open ForwardWall (Through flipSite)

def lag (p : Bool) := if p then 400 else 29
def wire (b : Block) (p : Bool) (t : Nat) := b.slot.f+2*t-lag p
def first (b : Block) := firstLane b.slot.code
def site (b : Block) (p : Bool) := if p=first b then b.d+1 else b.d+2
def arrival (b : Block) (p : Bool) := b.slot.flight+offset b.slot.code p
def prior (b : Block) (p : Bool) := arrival b p-1

def word (b : Block) (p : Bool) (x : Tape) :=
  steps x (arrival b p) (site b p)
def guard (b : Block) (p : Bool) (x : Tape) :=
  steps x (prior b p) (site b p-1)
def old (b : Block) (p : Bool) (x : Tape) :=
  steps x (prior b p) (site b p)

def phase (p : Bool) (t : Nat) := (wave t).testBit (lag p)
def sign (b : Block) (p : Bool) (t : Nat) := phase p t ^^ phase p (prior b p)

structure Difference (x y : Tape) (j : Nat) : Prop where
  above : Beyond y x j
  bit : y j=(!x j)

variable {b : Block} {v : Frame} {x y : Tape} {j t n : Nat} {p : Bool}

theorem Difference.edit (x : Tape) (j : Nat) : Difference x (flipSite x j) j := by
  refine ⟨?_,by simp [flipSite]⟩
  intro i e
  rw [flipSite,if_neg (by omega)]

theorem Difference.last (h : Difference x y j) :
    push y (j+2)=(push x (j+2) ^^ !x (j+1)) := by
  rw [push,push,h.bit,h.above (j+1) (by omega),h.above (j+2) (by omega)]
  cases x (j+2) <;> cases x (j+1) <;> cases x j <;> rfl

theorem Difference.pass (h : Difference x y j) (e : x (j+1)=false) :
    Difference (push x) (push y) (j+2) := by
  refine ⟨h.above.time 1,?_⟩
  rw [h.last,e]
  simp

theorem shape (h : Line v b) (p : Bool) :
    wire b p (arrival b p)=site b p ∧
    wire b p (prior b p)+2=site b p ∧ prior b p+1=arrival b p := by
  obtain ⟨a,c,d,_⟩ := h.active.circuit.arm.arrival
  have f : 400≤b.slot.f := by rw [h.front];unfold ForwardBroadcast.endAt;omega
  have := b.slot.code.isLt
  unfold wire arrival site prior first firstLane Block.d
  unfold arrival
  cases p <;> by_cases e : 16≤b.slot.code.val <;>
    simp [lag,offset,firstLane,e] <;> omega

theorem gate_position (b : Block) (p : Bool) :
    site b p=b.d+1 ∨ site b p=b.d+2 := by
  unfold site
  split <;> simp

theorem main_site (b : Block) : site b (first b)=b.d+1 := by simp [site]
theorem other_site (b : Block) : site b (!first b)=b.d+2 := by simp [site]

theorem leading (h : Line v b) (t : Nat) :
    Leading (steps b.base t) (b.slot.f+2*t) (wave t) := by
  have e := (ForwardBroadcast.send_leads v).travel (ForwardBroadcast.send_edge v)
    (ForwardBroadcast.tune v.e)
  rw [ForwardBroadcast.after _ _ (by unfold ForwardBroadcast.tune;omega),
      show wave (ForwardBroadcast.phase v.e+ForwardBroadcast.tune v.e)=wave 0 by
        cases v.e <;> rfl] at e
  have f : Leading b.base b.slot.f (wave 0) := by rw [h.base,h.front];exact e
  simpa only [wave_add,Nat.zero_add] using f.travel h.edge t

theorem clear (p : Bool) (t : Nat) : (wave t).testBit (lag p-1)=false := by
  have h : ∀ q : Bool, ∀ i : Fin 16,
      (flow ForwardReach.origin i.val).testBit (lag q-1)=false := by decide +kernel
  exact h p ⟨t%16,by omega⟩

theorem present (h : Line v b) (p : Bool) (t : Nat) :
    steps b.base t (wire b p t)=phase p t ∧
    steps b.base t (wire b p t+1)=false := by
  have f : 400≤b.slot.f := by rw [h.front];unfold ForwardBroadcast.endAt;omega
  have k : 1≤lag p ∧ lag p≤400 := by cases p <;> decide
  have e := leading h t
  refine ⟨e.bit _ (by unfold depth;omega) (by omega),?_⟩
  rw [wire,show b.slot.f+2*t-lag p+1=b.slot.f+2*t-(lag p-1) by omega,
    e.bit _ (by unfold depth;omega) (by omega),clear]

theorem before (h : Line v b) (p : Bool) (e : t≤prior b p) :
    wire b p t≤b.d := by
  have c := (shape h p).2.1
  have := gate_position b p
  unfold wire at *
  omega

theorem mark (h : Line v b) (a : Through x b.base b.d) (p : Bool)
    (e : t≤prior b p) : steps x t (wire b p t)=phase p t :=
  (a.time _ _ (before h p e)).trans (present h p t).1

theorem open_path (h : Line v b) (a : Through x b.base b.d) (p : Bool)
    (e : t<prior b p) : steps x t (wire b p t+1)=false := by
  have f : 400≤b.slot.f := by rw [h.front];unfold ForwardBroadcast.endAt;omega
  have k : lag p≤400 := by cases p <;> decide
  have u := before h p (Nat.le_refl _)
  exact (a.time _ _ (by unfold wire at *;omega)).trans (present h p t).2

def edited (x : Tape) (b : Block) (p : Bool) (t : Nat) :=
  flipSite (steps x t) (wire b p t)

theorem propagate (h : Line v b) (a : Through x b.base b.d) (p : Bool)
    (e : t+n≤prior b p) :
    Difference (steps x (t+n)) (steps (edited x b p t) n) (wire b p (t+n)) := by
  induction n with
  | zero => exact Difference.edit _ _
  | succ n ih =>
    have f : 400≤b.slot.f := by rw [h.front];unfold ForwardBroadcast.endAt;omega
    have k : lag p≤400 := by cases p <;> decide
    rw [←Nat.add_assoc,steps,steps,show wire b p (t+n+1)=wire b p (t+n)+2 by
      unfold wire;omega]
    exact (ih (by omega)).pass (open_path h a p (by omega))

/-- Hypothetical flip of the sender at the indicated physical tick.
The transit time ends at the receiver's actual write. -/
def comparison (x : Tape) (b : Block) (p : Bool) (t : Nat) :=
  steps (edited x b p t) (arrival b p-t) (site b p)

def Delivered (x : Tape) (b : Block) (p : Bool) (t : Nat) :=
  let w := steps x t (wire b p t)
  let r := w ^^ sign b p t
  word b p x=(old b p x ^^ (guard b p x || r)) ∧
  comparison x b p t=(old b p x ^^ (guard b p x || !r)) ∧
  comparison x b p t=(word b p x ^^ !guard b p x)

theorem deliver (h : Line v b) (a : Through x b.base b.d) (p : Bool)
    (e : t≤prior b p) : Delivered x b p t := by
  have w := propagate h a p (show t+(prior b p-t)≤prior b p by omega)
  rw [Nat.add_sub_of_le e] at w
  have k := shape h p
  have f : (steps x t (wire b p t) ^^ sign b p t)=
      steps x (prior b p) (wire b p (prior b p)) := by
    rw [mark h a p e,mark h a p (Nat.le_refl _),sign]
    rw [←Bool.xor_assoc];simp
  have r : word b p x=
      (old b p x ^^ (guard b p x || steps x (prior b p) (wire b p (prior b p)))) := by
    rw [word,old,guard,←k.2.2,steps,←k.2.1,push]
    rfl
  have z : comparison x b p t=(word b p x ^^ !guard b p x) := by
    rw [comparison,word,guard,show arrival b p-t=prior b p-t+1 by omega,
      ←k.2.2,steps,steps,←k.2.1]
    exact w.last
  unfold Delivered
  dsimp only
  rw [f,z,r]
  refine ⟨rfl,?_,rfl⟩
  cases guard b p x <;> simp

end Rule30.ForwardLanes

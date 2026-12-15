import Rule30.CompassGrowthCounterRaceCompose

/-!
Any finite list of refills gives an ordinary finite two-counter
table and a single split-input launch. Only the still-unspent
amount of Y enters the next phase. There is no cutoff on the
two operands or on the number of decrements in the first phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series
open Stop (detector)

def lead : List Nat → Nat
  | [] => 0
  | n::ns => lead ns+Layer.fee n

def build (s : Nat) : (ns : List Nat) → (lead ns<s) → Device s (lead ns) ns.sum
  | [],h => bottom h
  | n::ns,h =>
    let g : lead ns<s := by rw [lead] at h;omega
    Layer.compose (build s ns g) n h

theorem size (s : Nat) (ns : List Nat) (h : lead ns<s) :
    (build s ns h).labels.length=20+2*ns.length+ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have g : lead ns<s := by rw [lead] at h;omega
    rw [build]
    change (Layer.inventory (build s ns g) n).length=_
    rw [Layer.size,ih g,List.length_cons,List.sum_cons]
    omega

def stride (ns : List Nat) := lead ns+1
def controller (ns : List Nat) := build (stride ns) ns (Nat.lt_succ_self _)
def left (ns : List Nat) (x : Nat) := lead ns+stride ns*(x+ns.sum)
def right (ns : List Nat) (y : Nat) := lead ns+stride ns*y

variable (ns : List Nat) (x y : Nat)

def row := seed (left ns x) (right ns y)
def state : Two.Config (controller ns).Q := ⟨(controller ns).startLabel,x,y⟩

def changed (w : List Bool) :=
  Growth.input (left ns (Growth.operands w).1) (right ns (Growth.operands w).2)

def code : Encoding where
  left := Race.code.left
  right := Race.code.right
  start w := Race.code.start (changed ns w)
  data w := Race.code.data (changed ns w)

theorem encoded : (code ns).row (Growth.input x y)=row ns x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  change Race.code.row (changed ns (Growth.input x y))=_
  rw [changed,a]
  exact Race.encoded _ _

theorem separate (x' y' : Nat) (j : Int) :
    (j<0 → row ns x y j=row ns x y' j) ∧ (0≤j → row ns x y j=row ns x' y j) := by
  exact ⟨fun h => by simp [row,seed,h],fun h => by simp [row,seed,Int.not_lt.mpr h]⟩

theorem launch : (controller ns).simulation.Rel (state ns x y)
    ((code ns).row (Growth.input x y)) := by
  rw [encoded]
  exact (controller ns).beginAt _ _ 0 x y (by simp [left,stride]) (by simp [right,stride])

theorem correct :
    Halts (Two.step (controller ns).table) (Two.stopped (controller ns).table) (state ns x y) ↔
      detector.eventually ((code ns).row (Growth.input x y)) :=
  (controller ns).simulation.correct (launch ns x y)

theorem order : right ns y≤left ns x ↔ y≤x+ns.sum := by
  unfold left right
  rw [Nat.add_le_add_iff_left]
  have p : 0<stride ns := Nat.zero_lt_succ _
  exact ⟨fun h => Nat.le_of_not_gt (fun g => Nat.not_lt.mpr h (Nat.mul_lt_mul_of_pos_left g p)),
    Nat.mul_le_mul_left _⟩

theorem behavior : detector.eventually ((code ns).row (Growth.input x y)) ↔ y≤x+ns.sum := by
  rw [encoded,row,verdict,order]

theorem first (h : y≤x+ns.sum) :
    let z := (code ns).row (Growth.input x y)
    let t := due (right ns y)
    detector.fires (run z t) ∧ ∀ u<t,¬detector.fires (run z u) := by
  rw [encoded]
  exact wins ((order ns x y).mpr h)

theorem surplus (h : x+ns.sum<y) :
    let z := (code ns).row (Growth.input x y)
    let t := change (left ns x)
    Span (run z t) 12 11 (143*↑(stride ns*(y-(x+ns.sum)))-13) ∧
      Beacon.Armed (run z t) 0 := by
  have m : left ns x<right ns y := Nat.lt_of_not_ge (fun e => Nat.not_le.mpr h ((order _ _ _).mp e))
  rw [encoded]
  have u : stride ns*(y-(x+ns.sum))=right ns y-left ns x := by
    rw [right,left,Nat.mul_sub];omega
  rw [u]
  exact ⟨residual m,armed m⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series

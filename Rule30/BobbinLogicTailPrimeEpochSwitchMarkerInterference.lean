import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerPacket

/-! Equal spacing makes two packets collide in parallel. The first
write can succeed while its successor's literal data is already changed.
An independent bound applies to restoring arbitrary raw suffixes. -/

namespace Rule30.WriteChain.Marker

set_option maxHeartbeats 4000000

/-- The first pair (1,1) itself contains a control word beginning
at its data cell. Farther west it sees exactly the second station. -/
theorem overlap (d : Nat) (hd : 4≤d) (c a b : Bool) (tail : Tape) :
    let w := station d c true true (station d true a b tail)
    (fun j => w (2*d+j)) = station d true a b tail := by
  funext j
  dsimp only
  rw [station,if_neg (by omega)]
  by_cases h : j<4
  · rw [if_pos (by omega),show 2*d+j-(2*d-1)=j+1 by omega,
      station,if_pos (by omega)]
    match j with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  rw [if_neg (by omega),show 2*d+j-2*d=j by omega]

/-- Two operations are already taking place at the first arrival.
The second gets a local 1 immediately, independently of c. -/
theorem simultaneous (k : Nat) (c a b : Bool) (tail : Tape) :
    let d := 4*(k+1)
    let w := station d c true true (station d true a b tail)
    let v := evolve w d
    w (4*d) = b ∧ Marked v true ∧
      Marked (fun j => v (2*d+j)) (gate true a b) := by
  let d := 4*(k+1)
  let w := station d c true true (station d true a b tail)
  have hd : 4≤d := by unfold d;omega
  have e : (fun j => w (2*d+j)) = station d true a b tail :=
    overlap d hd c a b tail
  refine ⟨?_,?_,?_⟩
  · change w (4*d)=b
    rw [show 4*d=2*d+2*d by omega]
    exact (congrFun e (2*d)).trans (literals d hd true a b tail).2.2
  · have t := collision k c true true (station d true a b tail)
    rw [show gate c true true=true by cases c <;> rfl] at t
    exact t
  · have h := collision k true a b tail
    change Marked (evolve (station d true a b tail) d) _ at h
    rw [←e] at h
    apply markedOf h
    intro j _
    exact (offset w (2*d) d j).symm

theorem equalSpacingFails (k : Nat) (c b : Bool) (tail : Tape) :
    let d := 4*(k+1)
    let w := station d c true true (station d true false b tail)
    Marked (evolve w d) true ∧ evolve w d (2*d) ≠ w (4*d) := by
  obtain ⟨y,f,g⟩ := simultaneous k c false b tail
  refine ⟨f,?_⟩
  intro h
  have q : gate true false b=b := g.1.symm.trans (h.trans y)
  cases b <;> contradiction

/-- A 1 with blank cells to its west persists at the same offset in
the moving frame, whatever is to its east. -/
theorem leading {w : Tape} {j : Nat} (h : ∀i, j<i → w i=false)
    (t i : Nat) (hi : j≤i) : evolve w t i = w i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [evolve,shift,ih _ (by omega),ih _ (by omega),ih _ hi,h _ (by omega),
      h (i+1) (by omega)]
    simp

/-- A controller occupies the initial offsets below 2d+k. The challenge
is to return the m raw bits immediately following it on the same rays
after d ticks, for every choice of these bits, holding the rest fixed. -/
def Restores (controller : Tape) (k m d : Nat) : Prop :=
  ∀ w : Tape, (∀ j, j < 2*d+k ∨ 2*d+k+m ≤ j → w j = controller j) →
    ∀ i, i < m → evolve w d (k+i) = w (2*d+k+i)

/-- For every positive delay the requested literal width is at most
twice the delay. There is no restriction on either exterior. -/
theorem lowerBound {controller : Tape} {k m d : Nat} (hd : 0<d)
    (h : Restores controller k m d) : m ≤ 2*d := by
  apply Nat.le_of_not_gt
  intro long
  let j := 2*d+k
  let w : Tape := fun i => if i<j then controller i else decide (i=j)
  have top : ∀i, j<i → w i=false := by
    intro i hi
    simp [w,show ¬i<j by omega,show i≠j by omega]
  have one : w j=true := by simp [w]
  let v : Tape := fun i => if i<j+m then w i else controller i
  have same : ∀ i, i<j+m → v i=w i := fun _ l => if_pos l
  have e := h v (by
    intro i hi
    unfold v
    split
    · exact if_pos (by unfold j at *;omega)
    · rfl) (2*d) long
  rw [show k+2*d=j by unfold j;omega,cone same _ _ (by omega),leading top _ _ (by omega),
    one,same _ (by unfold j;omega),top _ (by unfold j;omega)] at e
  contradiction

end Rule30.WriteChain.Marker

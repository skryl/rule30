import Rule30.BobbinLogicTailPrimeEpochSwitchRun

/-!
The forward program writes the right counter, tests that new value for
zero on the following command, then uses the generated marker to gate
the next raw bit two ticks later. Every orbit of the forward program
has a visit to this sequence in each block of four commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Grid.Revisit.Visit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- This equality is the ordinary three-neighbor rule in the moving frame. -/
theorem drift (back : Bool) (s : Tape) (t i : Nat) :
    data back s (t+1) (i+2) =
      (data back s t (i+2) ^^ (data back s t (i+1) || data back s t i)) := by
  rw [data,Three.drift,show -↑(37+(i+2):Nat)+1= -↑(37+(i+1):Nat) by omega,
    show -↑(37+(i+2):Nat)+2= -↑(37+i:Nat) by omega]
  rfl

theorem handoff (back : Bool) (s : Tape) (j : Nat) :
    let v := state back s j
    data back s (time j+2) 6 =
      (visit back s j 6 ^^ ((v.mark == v.right.2) && (v.left.2 || v.left.1))) := by
  have e : ∀a b c d e : Bool,
      ((e ^^ (d || c)) ^^ ((d ^^ (c || b)) || (c ^^ (b || a)))) =
      (e ^^ ((d == c) && (b || a))) := by decide
  dsimp only [state,read,visit]
  rw [drift _ _ (_+1) 4,drift _ _ _ 4,drift _ _ _ 3,drift _ _ _ 2]
  exact e _ _ _ _ _

def ready (v : State) := v.select=true ∧ v.left.1=false

def Response (u v w : State) :=
  v.select=false ∧ v.left=u.left ∧ v.right=count false u.right ∧
    w.select=true ∧ w.left=count false v.left ∧ w.right=v.right ∧
    w.mark=(v.mark ^^ decide (number v.right=0))

private theorem branch (u : State) (h : ready u) :
    Response u (next false u) (next false (next false u)) := by
  rcases u with ⟨a,⟨b,c⟩,⟨d,e⟩,f,g⟩
  unfold ready at h
  obtain ⟨rfl,rfl⟩ := h
  unfold Response
  decide +revert +kernel

def operation (s : Tape) (j : Nat) :=
  let u := state false s j
  let v := state false s (j+1)
  let w := state false s (j+2)
  ready u ∧ Response u v w ∧
    data false s (time (j+2)+2) 6 =
      (visit false s (j+2) 6 ^^ (w.mark == w.right.2))

theorem operate {s : Tape} {j : Nat} (h : ready (state false s j)) :
    operation s j := by
  have b := branch _ h
  rw [←command,←command] at b
  have high : (state false s (j+2)).left.1=true := by
    rw [b.2.2.2.2.1,b.2.1,count,h.2]
    rfl
  refine ⟨h,b,?_⟩
  have w := handoff false s (j+2)
  dsimp only at w
  rwa [high,Bool.or_true,Bool.and_true] at w

/-- A signed comparison can present the exact zero predicate directly:
    the old marker chooses the polarity of the last controlled flip. -/
theorem zero {s : Tape} {j : Nat} (h : operation s j)
    (polarity : (state false s (j+1)).mark=(!(state false s (j+1)).right.2)) :
    data false s (time (j+2)+2) 6 =
      (visit false s (j+2) 6 ^^ decide (number (state false s (j+1)).right=0)) := by
  obtain ⟨_,⟨_,_,_,_,_,r,m⟩,w⟩ := h
  rw [w,r,m,polarity]
  exact (show ∀a b c : Bool, (a ^^ (((!b) ^^ c) == b))=(a ^^ c) by decide) _ _ _

private def four (u : State) := next false (next false (next false (next false u)))

private theorem four_steps (u : State) :
    let w := four u
    w.select=u.select ∧ w.left=(u.left.1,!u.left.2) ∧
      w.right=(u.right.1,!u.right.2) := by
  rcases u with ⟨a,⟨b,c⟩,⟨d,e⟩,f,g⟩
  decide +revert +kernel

theorem changes (s : Tape) (j : Nat) :
    let v := state false s j
    let w := state false s (j+4)
    w.select=v.select ∧ w.left=(v.left.1,!v.left.2) ∧
      w.right=(v.right.1,!v.right.2) := by
  have h := four_steps (state false s j)
  unfold four at h
  rw [←command,←command,←command,←command] at h
  exact h

private theorem start_phase (u : State) :
    ready u ∨ ready (next false u) ∨ ready (next false (next false u)) ∨
      ready (next false (next false (next false u))) := by
  rcases u with ⟨a,⟨b,c⟩,⟨d,e⟩,f,g⟩
  unfold ready
  decide +revert +kernel

theorem recurring (s : Tape) : ∃j<4,∀k,operation s (j+4*k) := by
  have first : ∃j<4,ready (state false s j) := by
    have z := start_phase (state false s 0)
    simp only [←command] at z
    rcases z with a|a|a|a
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,a⟩
    · exact ⟨2,by decide,a⟩
    · exact ⟨3,by decide,a⟩
  obtain ⟨j,l,e⟩ := first
  refine ⟨j,l,fun k => operate ?_⟩
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact e
  | succ k ih =>
    obtain ⟨a,b,_⟩ := changes s (j+4*k)
    rw [Nat.mul_succ,←Nat.add_assoc,ready,a,b]
    exact ih

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

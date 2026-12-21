import Rule30.ComplexityStridePacked

/-!
A two-cell extension of a moving frame. The stored bit changes cells
every turn and is XORed with a raw digit of the driving frame. The
driving frame is shielded from the stored bit. The hypotheses below
constrain three sites of that frame at the start of each turn.
-/
namespace Rule30.Complexity.Stride.Twin
set_option Elab.async false

/-- On even turns the pair is (1,v), on odd turns it is (v,0).
Positions in a pair run east to west. -/
def Pair (x : Row) (u : Int) (odd v : Bool) : Prop :=
  x u=(if odd then v else true) ∧ x (u-1)=(if odd then false else v)

def Code (odd b c d : Bool) : Prop :=
  if odd then b=true ∧ c=true else d=(b==c)

def Ready (x : Row) (u : Int) (odd : Bool) : Prop :=
  Code odd (x (u-2)) (x (u-3)) (x (u-4))

def phase (j : Nat) := decide (j%2=1)

def sum (d : Nat → Bool) (v : Bool) : Nat → Bool
  | 0 => v
  | j+1 => sum d v j ^^ d j

variable {x : Row} {u : Int} {v r : Bool}

theorem transition (g : Pair x u r v) (h : Ready x u r) :
    Pair (run x 2) (u-1) (!r) (v ^^ x (u-4)) := by
  have t (a b c d r v : Bool) (q : Code r b c d) :
      let z := if r then v else true
      let y := if r then false else v
      next a z y b c=(if !r then v ^^ d else true) ∧
      next z y b c d=(if !r then false else v ^^ d) := by
    unfold Code at q
    cases r <;> simp at q
    · subst d; decide +revert +kernel
    · rcases q with ⟨rfl,rfl⟩; decide +revert +kernel
  unfold Pair
  have a := pair x u 0
  have b := pair x u 1
  change run x 2 (u-1-0)=next (x (u-0+1)) (x (u-0)) (x (u-1)) (x (u-2)) (x (u-3)) at a
  change run x 2 (u-1-1)=next (x (u-1+1)) (x (u-1)) (x (u-2)) (x (u-3)) (x (u-4)) at b
  rw [Int.sub_zero,Int.sub_zero] at a
  rw [Int.sub_add_cancel] at b
  rw [a,b,g.1,g.2]
  exact t _ _ _ _ _ _ h

theorem change (j : Nat) : phase (j+1)=(!phase j) := by
  unfold phase
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem runPair {d : Nat → Bool} {n : Nat}
    (a : Pair x u false v)
    (q : ∀j<n, Ready (run x (2*j)) (u-j) (phase j))
    (wire : ∀j<n, run x (2*j) (u-j-4)=d j) :
    Pair (run x (2*n)) (u-n) (phase n) (sum d v n) := by
  induction n with
  | zero => simpa [phase,run,sum] using a
  | succ n ih =>
    have r := transition (ih (fun _ l => q _ (by omega)) (fun _ l => wire _ (by omega)))
      (q n (by omega))
    rw [wire n (by omega),←run_add,←Nat.mul_succ,←change,
      show u-↑n-1=u-↑(n+1:Nat) by omega] at r
    exact r

theorem opposite (d : Nat → Bool) (v : Bool) (j : Nat) :
    sum d (!v) j=(!sum d v j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sum,sum,ih]
    exact (by decide : ∀a b : Bool, ((!a) ^^ b)=(!(a ^^ b))) _ _

end Rule30.Complexity.Stride.Twin

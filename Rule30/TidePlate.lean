import Rule30.Basic

/-!
A left substrate for a moving edge. The current position has 42 possible
space-time phases. Only the phase and three payload bits are needed for
the decreasing rank on intervals without a shortening step.

The packed constants are witnesses. The kernel checks the ordinary local
rule for all phases, all low triples and all extensions by two cells.
-/
namespace Rule30.Tide

def phase (t : Nat) (i : Int) : Nat := ((10*i - ↑t) % 42).toNat

theorem small (t : Nat) (i : Int) : phase t i < 42 := by
  unfold phase
  omega


def stripe : Nat := 0x3882a6fac39
def nextOne : Nat := 0x211032111030204300200000501001111000210
def budget : Nat := 0x30b0500a70fc963030630000fc900eb850007000
def counter : Nat := 0x69a69a69a69a2d72c72d72d759658a59688a5495495492492205005208004c74c74c71c779278679278644544544514571c71c71c71c6db6c06db6c060c60060c3006596596596592962862965965451495451552042042045140c30c70c30d318218218248204104104104111011c11041c6cf6c36cf6c36836a668369a0a50990a59596246016246012d72c12d72c189688a8968965495495495490a00a00a00827df7c17df7c101e01e01e01e75d75d75d75d68e68268e68201900d01900108c60060c3005e35c05e38c02962802965808558498555555085085085087d37c77d37c779e79e79e79e75d75d75d75d71c71c71c71c64d64164d641

def ink (u : Nat) := stripe.testBit (u%42)
def substrate (t : Nat) : Row := fun i => ink (phase t i)
def skip (u : Nat) := (nextOne >>> (4*u)) % 16
def cost (u : Nat) := (budget >>> (4*u)) % 16

def rank (u : Nat) (a b c : Bool) :=
  (counter >>> (6*(8*u+a.toNat+2*b.toNat+4*c.toNat))) % 64

variable {t : Nat} {i : Int}

theorem back : phase t (i-1)=(phase t i+32)%42 := by
  unfold phase
  omega

theorem forth : phase t (i+1)=(phase t i+10)%42 := by
  unfold phase
  omega

theorem later : phase (t+1) i=(phase t i+41)%42 := by
  unfold phase
  omega

theorem west : phase (t+1) (i-1)=(phase t i+31)%42 := by
  unfold phase
  omega

theorem east : phase (t+1) (i+1)=(phase t i+9)%42 := by
  unfold phase
  omega

theorem periodic (t : Nat) (i : Int) : substrate t (i-21)=substrate t i := by
  unfold substrate phase
  congr 1
  omega

@[simp] theorem reduced (u : Nat) : ink (u%42)=ink u := by
  simp [ink]

private theorem transition (u : Fin 42) :
    localRule (ink (u.val+32)) (ink u.val) (ink (u.val+10))=ink (u.val+41) := by
  decide +revert +kernel

theorem shift (t : Nat) : step (substrate t)=substrate (t+1) := by
  funext i
  simp only [step,substrate,back,forth,later,reduced]
  exact transition ⟨_, small t i⟩

theorem whole (t : Nat) : run (substrate 0) t=substrate t := by
  induction t with
  | zero => rfl
  | succ t h => rw [run,h,shift]

private theorem next (u : Fin 42) :
    skip u.val ≤ 5 ∧ ink (u.val+10*skip u.val)=true := by
  decide +revert +kernel

theorem lit (t : Nat) (i : Int) : ∃ k : Int, i≤k ∧ k≤i+5 ∧ substrate t k=true := by
  have a := next ⟨_,small t i⟩
  dsimp only at a
  refine ⟨i+↑(skip (phase t i)),by omega,by omega,?_⟩
  unfold substrate
  rw [show phase t (i+↑(skip (phase t i)))=(phase t i+10*skip (phase t i))%42 by
    generalize skip (phase t i) = v
    unfold phase
    omega, reduced,a.2]

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

/-- A nonnegative advance k consumes at least three units of potential,
where two sites of credit are measured per unit of width. -/
private theorem bill (u : Fin 42) (k : Fin 9) :
    ink (u.val+32)=true →
    (k.val=0 → ink u.val=true ∨ ink (u.val+10)=false) →
    (0<k.val → ink u.val=true ∨ ink (u.val+10)=true) →
    3+cost ((u.val+41+10*k.val)%42) ≤ 2*k.val+cost u.val := by
  decide +revert +kernel

theorem boundedCost (u : Nat) : cost u ≤ 15 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem charge (u : Nat) (hu : u<42) (k : Nat)
    (p : ink (u+32)=true)
    (hold : k=0 → ink u=true ∨ ink (u+10)=false)
    (jump : 0<k → ink u=true ∨ ink (u+10)=true) :
    3+cost ((u+41+10*k)%42) ≤ 2*k+cost u := by
  by_cases b : k<9
  · exact bill ⟨u,hu⟩ ⟨k,b⟩ p hold jump
  have := boundedCost ((u+41+10*k)%42)
  omega

theorem runLimit (u : Fin 42) (a b c : Bool) : rank u.val a b c ≤ 38 := by
  decide +revert +kernel

/-- One of the first three mismatches fixes the entire new low triple.
These ranks exclude an infinite succession of such early mismatches. -/
theorem descent (q : Fin 42) (a b c d e : Bool) :
    let u := q.val
    let x := !ink u
    let y := localRule (ink (u+22)) (ink (u+32)) x
    let z := localRule (ink (u+32)) x a
    let r := localRule x a b
    let s := localRule a b c
    let v := localRule b c d
    let w := localRule c d e
    let m := rank u a b c
    (y≠ink (u+31) → rank ((u+31)%42) z r s < m) ∧
    (y=ink (u+31) → z≠ink (u+41) → rank ((u+41)%42) r s v < m) ∧
    (y=ink (u+31) → z=ink (u+41) → r≠ink (u+9) →
      rank ((u+9)%42) s v w < m) := by
  decide +revert +kernel

end Rule30.Tide

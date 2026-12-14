import Rule30.ForwardCarryCycle

/-!
At any common phase, the bit at the next station toggles or holds
according to the current station's bit. The two-bit return law is
binary increment with a fixed complement convention. The dependence
can be isolated by replacing the legal code word strictly below the
next site, while leaving the next site's own value arbitrary.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through)

def phase (y : Bool) (i t k : Nat) := rowAt (steps (seed y) t) i k

def low (y : Bool) (i t k : Nat) := phase y i t k (station y i).site

def high (y : Bool) (i t k : Nat) := phase y i t k (station y (i+1)).site

def mask (y : Bool) (i t : Nat) := (high y i t 1 ^^ high y i t 0) ^^ low y i t 0

theorem phase_start (y : Bool) (i t k : Nat) :
    phase y i t k=steps (rowAt (seed y) i k) t := by
  rw [phase,rowAt,rowAt,←steps_add,←steps_add,Nat.add_comm]

theorem phase_step (y : Bool) (i t k : Nat) :
    phase y i t (k+1)=steps (phase y i t k) (period i) := advance _ _ _

theorem phase_difference (y : Bool) (i t k : Nat) :
    Difference (phase y i t (k+1)) (phase y i t k) (station y i) := by
  rw [phase_step]
  exact ((reference y i t).repeat k).cycle

theorem phase_twice (y : Bool) (i t k : Nat) :
    Difference (phase y i t (k+2)) (phase y i t k) (station y (i+1)) := by
  rw [phase_step,phase_step,←steps_add,←double,phase_start,rowAt,←steps_add,←steps_add,←Nat.add_assoc,←steps_add]
  exact antiperiod y (i+1) (period i*k+t)

theorem low_step (y : Bool) (i t k : Nat) : low y i t (k+1)=(!low y i t k) :=
  (phase_difference y i t k).bit

theorem high_two (y : Bool) (i t k : Nat) : high y i t (k+2)=(!high y i t k) :=
  (phase_twice y i t k).bit

theorem transfer (y : Bool) (i t k : Nat) :
    high y i t (k+1)=(high y i t k ^^ (low y i t k ^^ mask y i t)) := by
  induction k with
  | zero =>
    unfold mask
    exact (show ∀ a b c : Bool,b=(a ^^ (c ^^ ((b ^^ a) ^^ c))) by decide) _ _ _
  | succ k ih =>
    change high y i t (k+2)=_
    rw [high_two,low_step,ih]
    exact (show ∀ a b c : Bool,(!a)=((a ^^ (b ^^ c)) ^^ ((!b) ^^ c)) by decide) _ _ _

/-- Binary increment at the actual phase of the primary write. -/
theorem written_carry (y : Bool) (i k : Nat) :
    let g := station y i
    let u := (station y (i+1)).site
    let a := steps (rowAt (seed y) i k) g.write
    let b := steps (rowAt (seed y) i (k+1)) g.write
    b g.site=(!a g.site) ∧ b u=(a u ^^ (a g.site ^^ mask y i g.write)) := by
  dsimp only
  rw [←phase_start,←phase_start]
  exact ⟨low_step _ _ _ _,transfer _ _ _ _⟩

variable {x z : Tape} {y : Bool} {g : Gate} {i t k : Nat}

theorem difference_xor (h : Through x z g.d) (n : Nat) :
    steps x n g.site=(x g.site ^^ (z g.site ^^ steps z n g.site)) := by
  by_cases b : x g.site=z g.site
  · have s : Through x z g.site := by
      intro j c
      by_cases a : j=g.site
      · rw [a,b]
      unfold Gate.site at a c
      exact h j (by omega)
    rw [s.time _ _ (Nat.le_refl _),b]
    exact (show ∀ u v : Bool,v=(u ^^ (u ^^ v)) by decide) _ _
  have a : Difference x z g := ⟨h,(show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ b⟩
  rw [(a.time n).bit,a.bit]
  exact (show ∀ u v : Bool,(!v)=((!u) ^^ (u ^^ v)) by decide) _ _

/-- The higher bit need not be the value on the reference orbit. -/
theorem controlled (h : Through x (phase y i t k) (station y (i+1)).d) :
    let g := station y i
    let u := (station y (i+1)).site
    steps x (period i) u=(x u ^^ (x g.site ^^ mask y i t)) := by
  have p := difference_xor h (period i)
  rw [←phase_step] at p
  have m := transfer y i t k
  unfold high low at m
  rw [m] at p
  dsimp only
  rw [p,h _ (increases y i)]
  exact (show ∀ a b c d : Bool,
    (a ^^ (b ^^ (b ^^ (c ^^ d))))=(a ^^ (c ^^ d)) by decide) _ _ _ _

/-- Substitute the other phase of the logical lower bit. -/
def exchange (y : Bool) (i t k : Nat) : Tape := fun j =>
  if (station y i).site≤j ∧ j≤(station y (i+1)).d then phase y i t (k+1) j
  else phase y i t k j

theorem alternative (y : Bool) (i t k : Nat) :
    Through (exchange y i t k) (phase y i t (k+1)) (station y (i+1)).d := by
  intro j h
  rw [exchange]
  split
  · rfl
  have b : j≤(station y i).d := by unfold Gate.site at *;omega
  exact ((phase_difference _ _ _ _).before _ b).symm

theorem switched (y : Bool) (i t k : Nat) :
    let a := phase y i t k
    let b := exchange y i t k
    let f := (station y i).site
    let u := (station y (i+1)).site
    (∀ j, j<f ∨ u≤j → b j=a j) ∧ b f=(!a f) ∧
    steps b (period i) u=(!steps a (period i) u) := by
  have s := alternative y i t k
  have eq : exchange y i t k (station y i).site=(!phase y i t k (station y i).site) :=
    (s _ (increases y i)).trans (phase_difference _ _ _ _).bit
  have e (j : Nat) (b : j<(station y i).site ∨ (station y (i+1)).site≤j) :
      exchange y i t k j=phase y i t k j := by
    unfold Gate.site at b
    rw [exchange,if_neg (by unfold Gate.site;omega)]
  refine ⟨e,eq,?_⟩
  dsimp only
  have p := controlled s
  have q := controlled (x:=phase y i t k) (y:=y) (i:=i) (t:=t) (k:=k) (fun _ _ => rfl)
  dsimp only at p q
  rw [p,q,eq,e _ (.inr (Nat.le_refl _)),Bool.not_xor,Bool.xor_not]

end Rule30.ForwardCarry

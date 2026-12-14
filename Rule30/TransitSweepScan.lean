import Rule30.TransitSweepTape

/-!
Every itinerary gives a chronological computation with a new control
address at each gate. The two consumed bits recover the entire old
register from the new one. The leading three digits, physical pulse
and output are real cells on every visit. For any prescribed depth
the following digits are also real cells at sufficiently late starts.
-/
namespace Rule30.Transit.Sweep
open Arithmetic (Tape Agree)
open Carrier (ray)
open Wake (tap)

def visit (d : Device) (n q : Nat) : Nat → Nat
  | 0 => q
  | i+1 => route d (n+i) (visit d n q i)

def tick (d : Device) (n q i : Nat) :=
  moment d (n+i) (visit d n q i)

def state (d : Device) (n q i : Nat) : Tape :=
  bank d (n+i) (visit d n q i)

def operand (d : Device) (n q i : Nat) :=
  (state d n q i 1,state d n q i 2)

variable (d : Device) (n q i : Nat)

theorem visit.add (k : Nat) :
    visit d n q (i+k)=visit d (n+i) (visit d n q i) k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [← Nat.add_assoc i,visit,visit,ih,← Nat.add_assoc n]

theorem state.suffix (k : Nat) :
    state d n q (i+k)=state d (n+i) (visit d n q i) k := by
  rw [state,state,visit.add,Nat.add_assoc]

theorem step :
    state d n q (i+1)=action d (n+i) (state d n q i) :=
  (simulates d (n+i) (visit d n q i)).symm

theorem scan :
    state d n q (i+1) 0=(gate d (n+i)).apply
      (state d n q i 0) (state d n q i 1) (state d n q i 2) := by
  rw [step,action,branch.head]
  rfl

theorem reverse :
    restore d (n+i) (state d n q i 0) (state d n q i 1) (state d n q (i+1))=
      drop (state d n q i) := by
  rw [step,action,(undo d _ _ _ _).1]

theorem schedule :
    tick d n q (i+1)=tick d n q i+
      elapsed d (n+i) (state d n q i 0) (state d n q i 1) :=
  selected d (n+i) (visit d n q i)

theorem later :
    tick d n q i+flight d (n+i)+1<tick d n q (i+1) :=
  chronological d (n+i) (visit d n q i)

theorem late : q≤tick d n q i := by
  induction i with
  | zero =>
    have le := Nat.mul_le_mul_right q (period.pos n)
    change q≤start d n+period n*q
    omega
  | succ i ih => have := later d n q i;omega

theorem raw (j : Nat) (settled : d.settle (level (n+i)+j)≤tick d n q i) :
    state d n q i j=ray d.row (tick d n q i+delay d (n+i) j)
      (tap d.row d.a (level (n+i)+j)) :=
  d.actual (Nat.le_trans settled (Nat.le_add_right ..))

theorem finite (m width : Nat) (lo : d.settle (level (n+m)+width)≤q)
    (h : i≤m) (j : Nat) (lt : j<width) :
    state d n q i j=ray d.row (tick d n q i+delay d (n+i) j)
      (tap d.row d.a (level (n+i)+j)) :=
  raw d n q i j (Nat.le_trans (d.mono (by unfold level;omega))
    (Nat.le_trans lo (late d n q i)))

theorem physical :
    let t := tick d n q i
    let s := tick d n q (i+1)
    let j := address d (n+i)
    let l := tap d.row d.a (level (n+i)+1)
    let k := address d (n+i+1)
    let u := t+flight d (n+i)
    let a := ray d.row t j
    let b := ray d.row t l
    let c := ray d.row u k
    let g := gate d (n+i)
    t≤u ∧ u+1<s ∧
      state d n q i 0=a ∧ operand d n q i=(b,c) ∧
      ray d.row u (k-3)=g.pulse a b ∧ ray d.row u (k-2)=g.pulse a b ∧
      ray d.row u (k-1)=false ∧ ray d.row (u+1) k=g.apply a b c ∧
      ray d.row s k=ray d.row (u+1) k ∧
      state d n q (i+1) 0=ray d.row s k := by
  let r := visit d n q i
  let h := start.ready d (n+i)
  have a := control h r
  have b := line.raw h r 1 (by decide)
  have c := receiver h r
  have w := answer h r
  have z := physical_gate d (n+i) r
  have g := toffoli d (n+i) r
  unfold gate bank at z g
  rw [a,b] at z g
  rw [c] at g
  obtain ⟨p₁,p₂,p₃,_⟩ := transmitted h r
  have y := control (start.ready d (n+i+1)) (route d (n+i) r)
  refine ⟨Nat.le_add_right ..,later d n q i,a,Prod.ext b c,
    p₁.trans z,p₂.trans z,p₃,w.symm.trans g,?_,y⟩
  exact y.symm.trans ((pass d (n+i) r).trans w)

end Rule30.Transit.Sweep

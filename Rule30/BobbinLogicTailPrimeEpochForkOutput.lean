import Rule30.BobbinLogicTailPrimeEpochForkState

/-!
The active address toggles on every six-tick command. At the same
dates address 121 reads the active bit for both selector choices.
Three ticks later the two addresses separately expose the selected
rail and a constant high on the other rail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


def reading (x : Row) (t : Nat) (c d : Bool) :=
  Rule30.run x t (65-↑t)=c ∧
  Rule30.run x t (115-↑t)=(c && d) ∧
  Rule30.run x t (121-↑t)=d ∧
  Rule30.run x (t+3) (115-↑(t+3:Nat))=(!c || d) ∧
  Rule30.run x (t+3) (121-↑(t+3:Nat))=(c || !d)

def value (d : Bool) : Nat → Bool
  | 0 => d
  | n+1 => !value d n

def stream (x : Row) (c d : Bool) :=
  ∀j,reading x (108+6*j) c (value d j)

private theorem decoded : ∀ c d : Bool,
    (state c d).testBit 65=c ∧
    (state c d).testBit 115=(c && d) ∧ (state c d).testBit 121=d := by
  decide +kernel

private theorem later : ∀ c d : Bool,
    let b := motion (exactBand 122 (state c d)) 3
    b.mask.testBit 115=true ∧ b.mask.testBit 121=true ∧
    b.bits.testBit 115=(!c || d) ∧ b.bits.testBit 121=(c || !d) := by
  decide +kernel

variable {x : Row} {c d : Bool} {t : Nat}

theorem report (h : Holds (ray x t) 122 (state c d)) : reading x t c d := by
  obtain ⟨e,f,g⟩ := decoded c d
  obtain ⟨l,m,r,s⟩ := later c d
  have u := h.initial.go 3
  rw [←Carrier.add] at u
  exact ⟨(h.known 65 (by decide)).trans e,(h.known 115 (by decide)).trans f,
    (h.known 121 (by decide)).trans g,(u.known 115 l).trans r,(u.known 121 m).trans s⟩

theorem transfer (h : Holds (ray x 108) 122 (state c d)) (j : Nat) :
    Holds (ray x (108+6*j)) 122 (state c (value d j)) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Carrier.add,value]
    exact cycle ih

theorem outputs (h : Holds (ray x 108) 122 (state c d)) : stream x c d :=
  fun j => report (transfer h j)

theorem free (h : Holds x 66 (control c)) : ∃d,stream x c d := by
  obtain ⟨r,g⟩ := settles h
  exact ⟨r,outputs g⟩

theorem operation (h : Holds x 66 (control c)) (j : Nat) :
    let t := 108+6*j+3
    let a := fun q k => ray x (t+q) k
    a 6 115=(a 0 115 ^^ c) ∧ a 6 121=(a 0 121 ^^ !c) := by
  obtain ⟨d,g⟩ := free h
  have p := (g j).2.2.2
  have q := (g (j+1)).2.2.2
  rw [value,show 108+6*(j+1)+3=108+6*j+3+6 by omega] at q
  dsimp only [ray,Nat.add_zero]
  rw [p.1,p.2,q.1,q.2]
  generalize value d j=b
  cases c <;> cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork

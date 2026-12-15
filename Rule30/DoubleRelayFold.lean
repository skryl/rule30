import Rule30.DoubleRelayWireInput

/-!
Interleaved transfers. Consume Y in groups of four, adding one
to X per complete group. Write the parity of the leftover two
bits into Y. Move each X unit back to Y twice, then repeat.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold

inductive Label where
  | first | second | third | fourth | save
  | keep3 | keep2 | keep1 | keep | add2 | add1 | add
  | scan | plus | twice | test | restore | again
  | judge | halt | spin
  deriving Repr, DecidableEq

def table : Label → Instr Label
  | .first => .decY .second .keep3
  | .second => .decY .third .add2
  | .third => .decY .fourth .add1
  | .fourth => .decY .save .keep
  | .save => .incX .first
  | .keep3 => .decY .keep2 .keep2
  | .keep2 => .decY .keep1 .keep1
  | .keep1 => .decY .keep .keep
  | .keep => .decY .scan .scan
  | .add2 => .decY .add1 .add1
  | .add1 => .decY .add .add
  | .add => .incY .scan
  | .scan => .decX .plus .judge
  | .plus => .incY .twice
  | .twice => .incY .test
  | .test => .decX .restore .again
  | .restore => .incX .scan
  | .again => .decX .first .first
  | .judge => .decY .halt .spin
  | .halt => .halt
  | .spin => .decY .spin .spin

abbrev State := Config Label
def begin (a y : Nat) : State := ⟨.first,a,y⟩
def sum (k : Nat) (q : Bool) := 2*k+q.toNat
def mix (b q : Bool) := if b then !q else q
def final (q : Bool) : State := ⟨if q then .halt else .spin,0,0⟩

inductive Part where
  | debit (a n : Nat) (b : Bool)
  | credit (r h : Nat)
  | finish
  deriving Repr, DecidableEq

namespace Part

def start : Part → Bool → State
  | .debit a n b,q => begin a (sum (sum n b) q)
  | .credit r h,q => ⟨.scan,r+1,sum h q⟩
  | .finish,q => ⟨.scan,0,q.toNat⟩

def arrive : Nat → Part
  | 0 => .finish
  | r+1 => .credit r 0

def resume : Part → Option Part
  | .debit a 0 _ => some (arrive a)
  | .debit a (n+1) b => some (.debit (a+1) n b)
  | .credit 0 h => some (.debit 0 ((h+1)/2) (Wire.low (h+1)))
  | .credit (r+1) h => some (.credit r (h+1))
  | .finish => none

def out : Part → Bool → Bool
  | .debit _ 0 b,q => mix b q
  | _,q => q

def next (k : Part) (q : Bool) :=
  match k.resume with
  | some j => j.start (k.out q)
  | none => final (k.out q)

def steps : Part → Nat
  | .finish => 2
  | _ => 5

def during (k : Part) (q : Bool) (i : Nat) := iterateSource (step table) (k.start q) i

theorem half (n : Nat) : sum (n/2) (Wire.low n)=n := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [sum,Wire.low,h] <;> omega

theorem transfer (a : Nat) (q : Bool) : (arrive a).start q=⟨.scan,a,q.toNat⟩ := by
  cases a <;> simp [arrive,start,sum]

private theorem four (a y : Nat) :
    iterateSource (step table) (begin a (y+4)) 5=begin (a+1) y := by
  simp [iterateSource,step,table,begin]

theorem complete (k : Part) (q : Bool) : k.during q k.steps=k.next q := by
  cases k with
  | debit a n b =>
    cases n with
    | zero =>
      rw [next,resume]
      simp only [transfer]
      cases b <;> cases q <;> rfl
    | succ n =>
      rw [during,start,show sum (sum (n+1) b) q=sum (sum n b) q+4 by unfold sum;omega]
      exact four _ _
  | credit r h =>
    cases r with
    | zero =>
      change iterateSource (step table) ⟨.scan,1,sum h q⟩ 5=
        begin 0 (sum (sum ((h+1)/2) (Wire.low (h+1))) q)
      rw [half]
      simp [iterateSource,step,table,begin,sum];omega
    | succ r => simp [during,steps,next,start,resume,out,iterateSource,step,table,sum];omega
  | finish => cases q <;> rfl

theorem one (k : Part) (q : Bool) (i : Nat) :
    step table (k.during q i)=k.during q (i+1) := by
  unfold during
  generalize k.start q=s
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [iterateSource,iterateSource]
    exact ih _

theorem running (k : Part) (q : Bool) {i : Nat} (e : i<k.steps) :
    ¬stopped table (k.during q i) := by
  by_cases f : k=finish
  · subst k
    rw [steps] at e
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> exact fun h => by cases h
  have t : ¬stopped table (k.next q) := by
    cases k with
    | finish => contradiction
    | debit a n b => cases a <;> cases n <;> exact fun h => by cases h
    | credit r h => cases r <;> exact fun w => by cases w
  intro s
  have u (j : Nat) (l : i≤j) : stopped table (k.during q j) := by
    induction j with
    | zero => rwa [show 0=i by omega]
    | succ j ih =>
      by_cases a : i=j+1
      · rwa [←a]
      have d := ih (by omega)
      rw [←one]
      have g : step table (k.during q j)=k.during q j := fixed d 1
      rwa [g]
  apply t
  rw [←complete];exact u _ (by omega)

end Part
end Rule30.Two.Feedback.Five.Watch.Fold

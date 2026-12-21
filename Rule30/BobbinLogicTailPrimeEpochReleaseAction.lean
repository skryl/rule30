import Rule30.BobbinLogicTailPrimeEpochReleaseLayout

/-!
Read the address written by the two generated inputs and the literal
address. The target at the next time uses those two bits as its actual
neighbors. Both observations are ordinary cells of a single orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {α : Type}

def key (u : Fin 4) (b : Bool) := (u.val+5-2*b.toNat)%4
def selected (u d : Fin 4) (b y : Bool) :=
  y ^^ d.val.testBit 0 ^^ decide (d.val=key u b)

private theorem code_bits : ∀ (u d : Fin 4) (b y : Bool),
    let z := addr u d b
    let f := (code u d b y).testBit
    f 1=(!b) ∧ f 5=z.testBit 0 ∧ f 6=z.testBit 1 ∧
    f 7=selected u d b y ∧
    (f 7 ^^ (f 6 || f 5))=(selected u d b y ^^ decide (z≠0)) := by
  decide +kernel

theorem fields {s : Tape} {d : Fin 4} {y : Bool}
    (h : Same 8 s (raw d y).testBit) (i : Nat) (b : Bool) :
    let u := pos i
    let z := addr u d b
    let f := result i b s
    f 1=(!b) ∧ f 5=z.testBit 0 ∧ f 6=z.testBit 1 ∧
    f 7=selected u d b y ∧
    (f 7 ^^ (f 6 || f 5))=(selected u d b y ^^ decide (z≠0)) := by
  have e := action h i b
  dsimp only
  rw [e 1 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide)]
  exact code_bits _ _ _ _

theorem physical (a : α → Bool) (u : Tally.Program α) (r : Formula α)
    (d : Fin 4) (y : Bool) (s : Tape) :
    let v := pos (Tally.total a u)
    let b := r.eval a
    let z := addr v d b
    let x := board a u r (plug d y s)
    let t := tick (index a u r)
    let f := data x (boundary u r) t
    f 1=(!b) ∧ f 5=z.testBit 0 ∧ f 6=z.testBit 1 ∧
    f 7=selected v d b y ∧
    data x (boundary u r) (t+1) 7=(selected v d b y ^^ decide (z≠0)) := by
  have h := fields (loaded d y s) (index a u r) (r.eval a)
  dsimp only at h ⊢
  rw [(align a u r).2] at h
  have e := useAddress (initial a u r (plug d y s)) (boundary u r) (tick (index a u r))
  change data (board a u r _) _ _ 7=_ at e
  rw [e]
  change _ ∧ _ ∧ _ ∧ _ ∧ (data (board a u r _) _ _ 7 ^^
    (data (board a u r _) _ _ 6 || data (board a u r _) _ _ 5))=_
  rw [output]
  exact h

def single (p : Formula α) : Tally.Program α := [(p,1)]

/-- Two computed formula results, both present as bits, compute the
masked carry followed immediately by the masked sum. -/
theorem computed (a : α → Bool) (p r : Formula α) (y : Bool) (s : Tape) :
    let n := boundary (single p) r
    let x := board a (single p) r (plug 0 y s)
    let t := tick (index a (single p) r)
    let f := data x n t
    f 5=p.eval a ∧ f 6=r.eval a ∧
    f 7=(y ^^ (p.eval a && r.eval a)) ∧ data x n (t+1) 7=(y ^^ p.eval a ^^ r.eval a) := by
  have e : Tally.total a (single p)=(p.eval a).toNat := by
    unfold single Tally.total Tally.score
    cases g : p.eval a <;> simp [g]
  have h := (physical a (single p) r 0 y s).2
  rw [e] at h
  dsimp only
  generalize p.eval a=m at h ⊢
  generalize r.eval a=n at h ⊢
  cases m <;> cases n <;> cases y <;> exact h

def bit (d : Bool) : Fin 4 := ⟨d.toNat,by cases d <;> decide⟩

/-- With no weighted terms the observation time is fixed. Here the
other adder input is a literal, loaded independently of the target. -/
theorem halfAdder (a : α → Bool) (r : Formula α) (d y : Bool) (s : Tape) :
    let n := boundary [] r
    let x := board a [] r (plug (bit d) y s)
    let t := tick (offset (Initial.program [] r))
    let f := data x n t
    f 1=(!r.eval a) ∧ f 5=d ∧ f 6=(r.eval a ^^ d) ∧
    f 7=(y ^^ (r.eval a && d)) ∧ data x n (t+1) 7=(y ^^ r.eval a ^^ d) := by
  have h := physical a [] r (bit d) y s
  dsimp only
  simp only [index,Tally.total,List.map_nil,List.sum_nil,Nat.add_zero] at h
  have e : ∀d b y : Bool,
      let z := addr (pos 0) (bit d) b
      z.testBit 0=d ∧ z.testBit 1=(b ^^ d) ∧
      selected (pos 0) (bit d) b y=(y ^^ (b && d)) ∧
      (selected (pos 0) (bit d) b y ^^ decide (z≠0))=(y ^^ b ^^ d) := by decide +kernel
  obtain ⟨f,g,j,k⟩ := e d (r.eval a) y
  rw [f,g,k,j] at h
  exact h

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

import Rule30.BobbinLogicReturnCyclerTwinTuring

/-!
For an arbitrary partial transition table, an undefined instruction
means halt. A fixed bound supplies an entire sequence of observations
on one binary FIFO word. No unbounded controller is asserted.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
variable {σ : Type}

abbrev Table (σ : Type) := σ → Bool → Option (Move σ)
variable (p : Table σ)

def advance (d : Move σ) (c : Config σ) : Config σ :=
  step (fun _ _ => d) c

/-- The first undefined entry may be the initial instruction or
the instruction encountered immediately after move n. -/
def HaltsBy (c : Config σ) : Nat → Prop
  | 0 => p c.state c.head=none
  | n+1 => match p c.state c.head with
    | none => True
    | some d => HaltsBy (advance d c) n

def total : Machine (Option σ)
  | none,b => ⟨none,b,false⟩
  | some s,b => match p s b with
    | none => ⟨none,b,false⟩
    | some d => ⟨some d.state,d.write,d.left⟩

def report : Test (Option σ)
  | none,_ => true
  | some s,b => (p s b).isNone

def embed (c : Config σ) : Config (Option σ) :=
  ⟨some c.state,c.head,c.west,c.east⟩

theorem increment (m : Machine σ) (c : Config σ) (n : Nat) :
    run m c (n+1)=run m (step m c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,run]

theorem stuck (c : Config (Option σ)) (h : c.state=none) (n : Nat) :
    (run (total p) c n).state=none := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [run,step,ih,total,Bool.false_eq_true,if_false]

theorem correct (c : Config σ) (n : Nat) :
    let d := run (total p) (embed c) n
    report p d.state d.head=true ↔ HaltsBy p c n := by
  induction n generalizing c with
  | zero => simp [run,report,embed,HaltsBy]
  | succ n ih =>
    dsimp only
    rw [increment,HaltsBy]
    cases g : p c.state c.head with
    | none =>
      have s : (step (total p) (embed c)).state=none := by
        simp only [step,embed,total,g,Bool.false_eq_true,if_false]
      rw [stuck p _ s]
      exact iff_of_true rfl True.intro
    | some d =>
      have s : step (total p) (embed c)=embed (advance d c) := by
        simp only [step,embed,total,g,advance]
        cases d.left <;> rfl
      rw [s]
      exact ih _

theorem halts (k : Nat) (s : σ) :
    ∃ c d, ∀ (b : Bool) (west east : List Bool) (n : Nat), n≤k →
      let w := start k c d b west east
      (line source w (stamp w (244*n+91)))[2]?=some true ↔
        HaltsBy p ⟨s,b,west,east⟩ n := by
  obtain ⟨c,d,h⟩ := observe (total p) (report p) k (some s)
  refine ⟨c,d,fun b west east n l => ?_⟩
  dsimp only
  rw [h b west east n l,Option.some.injEq]
  exact correct p ⟨s,b,west,east⟩ n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing

import Rule30.GridRevisitVisitDuetBoard

/-!
A single-cell causal test. Set just the first result to either bit.
Forty-two ticks later the second instruction has acted on that new
physical input. All address cells are unchanged. The ordinary run
requires no substitutions.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {s : Tape} {u : Program}
open Logic (Six chunk)

def trial (x : Row) (i : Nat) (c : Bool) :=
  Rec.trial x (middle i) (↑(middle i)-6) c

def read (x : Row) (i : Nat) (c : Bool) : Tape :=
  fun r => run (trial x i c) 42 (↑(finish i)-1-↑r)

theorem bridge (x : Row) (i : Nat) (c : Bool) :
    (∀r<5,read x i c r=raw x (finish i) r) ∧
    read x i c 5=(raw x (finish i) 5 ^^ (raw x (middle i) 5 ^^ c)) := by
  by_cases h : c=raw x (middle i) 5
  · have g : trial x i c=run x (middle i) := by
      funext j
      by_cases e : j=↑(middle i)-6
      · rw [trial,Rec.trial,if_pos e,h,raw,e]
        congr 1
        omega
      rw [trial,Rec.trial,if_neg e]
    have z : read x i c=raw x (finish i) := by
      funext r
      rw [read,g,←run_add,raw]
      rfl
    rw [z,h]
    simp
  have e : c=(!raw x (middle i) 5) := by
    cases c <;> cases f : raw x (middle i) 5 <;> simp_all
  have g : trial x i c=Write.change x (middle i) := by
    rw [trial,e]
    rfl
  have z := Write.persistent x (middle i) 42
  rw [show middle i+42=finish i from rfl,←g] at z
  refine ⟨z.1,z.2.trans ?_⟩
  rw [e]
  simp [Write.raw,raw]

theorem reread (i a : Nat) (b : Bool) (v : Selector) (c : Bool) :
    let x := picture i a (choose b v)
    (∀r<5,read x i c r=raw x (start i) r) ∧
    read x i c 5=(c ^^ (second v).testBit ((a+i)%4)) := by
  obtain ⟨f,h⟩ := execute i a b v
  obtain ⟨g,p⟩ := bridge (picture i a (choose b v)) i c
  refine ⟨fun k l => (g _ l).trans ((h.1 k l).trans (f.1 k l)),?_⟩
  rw [p,h.2]
  exact (by decide : ∀a b c : Bool,(a ^^ b ^^ (a ^^ c))=(c ^^ b)) _ _ _

end Rule30.Grid.Revisit.Visit.Duet

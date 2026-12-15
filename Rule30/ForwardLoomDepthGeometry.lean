import Rule30.ForwardLoomDepthInterval

/-! Contact site, time, second test and detector geometry.
None use either operand separately. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Balance (Station record)
open ForwardLoom.Scale (flips stop)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (trials)
open Rotor.Front.Pair.Compass.Queue.Flare
open Duel (terms)

def ticks (N : Nat) := (Focus.Path.seed program).P*age (reference N)
def reserve (N : Nat) := max (Duel.budget N) (ticks N)
def checks (N : Nat) := 2*reserve N+4*(N/14)+1
def polarity (N : Nat) := Focus.sense (basis (reference N)) (address (reference N))
def turns (N : Nat) := N/14+(if polarity N then 0 else 1)
def limit (N : Nat) := 2*(N/14)+reserve N
def site (N : Nat) : Int := 1165+24732*↑(checks N)+288*↑(turns N)
def finish (N : Nat) := 1085+80163*checks N+954*turns N+4203*limit N
def decision (N : Nat) := ticks N+finish N+612

variable (m n : Nat) (b : Bool)

theorem shape :
    let s := station m n
    trials s.tape=checks (size m n) ∧ flips s.tape=turns (size m n) ∧
    s.threshold=limit (size m n) := by
  dsimp only
  have g (w : ForwardLoom.Weave.Script) (k : Nat) :
      flips (ForwardLoom.Escort.guard k w)=flips w := by
    induction k with
    | zero => rfl
    | succ k h => exact h
  refine ⟨?_,?_,rfl⟩
  · rw [Station.tape,(ForwardLoom.Escort.balance _ true _).2,Gate.program,
      ForwardLoom.Escort.adjust,checks,←dimensions,
      show (station m n).reserve=reserve (size m n) from rfl]
    split <;> simp only [trials,show (station m n).work=record (terms m n) from rfl,
      (ForwardLoom.Balance.shape _).1] <;> omega
  rw [Station.tape,g,Gate.program,ForwardLoom.Escort.adjust,turns,←dimensions,
    show (station m n).sense=polarity (size m n) from rfl]
  split <;> simp only [flips,show (station m n).work=record (terms m n) from rfl,
    (ForwardLoom.Balance.shape _).2] <;> omega

theorem geometry :
    let s := station m n
    let N := size m n
    s.ticks=ticks N ∧ s.point=site N ∧ stop s.tape s.threshold=finish N := by
  dsimp only
  have f := ForwardLoom.Scale.layout (station m n).tape (station m n).threshold
  rw [(shape m n).1,(shape m n).2.1,(shape m n).2.2] at f
  refine ⟨rfl,f.1,?_⟩
  rw [(shape m n).2.2];exact f.2.1

theorem timed :
    ticks (size m m)=(clock m m b).P*age m := by
  rw [ticks,show reference (size m m)=m from center m]
  rfl

theorem measured :
    let s := station m m
    let x := run (start m m b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.threshold+b.toNat := by
  dsimp only
  rw [start,Station.contact,Station.value]
  change _+ForwardLoom.Weave.score (record (terms m m)) ((station m m).answer (entry m m b))=
    2*(size m m/14)+(station m m).reserve+b.toNat
  rw [receives,←dimensions]
  have f := ForwardLoom.Balance.tally (terms m m) b
  rw [Duel.value,Int.sub_self,show ∀ a,ForwardLoom.Balance.signed a 0=0 by
    intro a;cases a <;> rfl] at f
  omega

end Rule30.SparseTag.Depth

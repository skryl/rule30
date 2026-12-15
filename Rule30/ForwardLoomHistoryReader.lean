import Rule30.ForwardLoomHistoryParse

/-! A passive decoder at all launches. No tag iteration is needed
in the decoder. It does not decide if a tick was a launch. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch launchRead launchRead_correct)
open Focus.Path (seed state elapsed)
open Prefix (End)
open Sync (stamp)

def Visit.period (v : Visit) := (seed program).P*
  (Sync.common (v.m+v.n)/Sync.candidate (v.m+v.n) v.m v.b)

def Visit.decode (v : Visit) : Nat × State :=
  launchRead program (launch 0 (Duel.raw v.m v.n v.b)+v.t/v.period)

def read (r : Int) (x : Bits) := (recover r x).map Visit.decode

def visit (m n : Nat) (b : Bool) (i : Nat) : Visit := ⟨m,n,b,stamp m n b i⟩

variable {m n i q : Nat} {b : Bool} {r : Int}

theorem stride (v : Visit) : v.period=(clock v.m v.n v.b).P := by
  rw [Visit.period,Sync.candidateAge]
  rfl

theorem decoded (h : Focus.Path.live program (Duel.raw m n b) i) :
    (visit m n b i).decode=(i,state program (Duel.raw m n b) i) := by
  obtain ⟨a,d⟩ := Focus.Path.reaches h
  rw [Visit.decode,stride]
  dsimp only [visit]
  rw [clockTime,Nat.mul_div_cancel_left _ (clock m n b).positive,d,launchRead_correct,←a,
    Nat.mul_div_cancel_left _ (by decide : 0<3)]

theorem launchState (h : Focus.Path.live program (Duel.raw m n b) i)
    (a : span (Duel.size m n)<q) :
    let v := visit m n b i
    read v.edge (sample v.row v.edge q)=some (i,state program (Duel.raw m n b) i) := by
  dsimp only
  rw [read,enoughCells (visit m n b i) a]
  exact congrArg some (decoded h)

theorem terminal {s : State} {x : Row} (h : simulation.Rel s x) (a : End x r) :
    ∃ i k,∀ q>k,read r (sample x r q)=some (i,s) := by
  cases h with
  | launch m n b i h =>
    refine ⟨i,span (Duel.size m n),?_⟩
    intro q l
    have g : r=(visit m n b i).edge := a.unique (visit m n b i).last
    rw [g]
    exact launchState h.live l

theorem unending (m i : Nat) (a : span (Duel.size m m)<q) :
    let v := visit m m false i
    read v.edge (sample v.row v.edge q)=some (i,state program (Duel.raw m m false) i) :=
  launchState (fun j _ => perpetual m j) a

end Rule30.SparseTag.History

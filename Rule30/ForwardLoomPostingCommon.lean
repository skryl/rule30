import Rule30.ForwardLoomPostingReturn

/-! Length-only release geometry and detector times. -/
namespace Rule30.SparseTag.Posting
open Offset (width pair fields raw length central representative chosen center source)
open Offset (depth amount recovery)
open ForwardLoom.Scale (detector)

def template (N : Nat) := plan (depth N-1) (amount N) []
def ticks (N : Nat) := (template N).ticks
def trials (N : Nat) := 2*Duel.budget N+4*width (amount N)+4
def turns (N : Nat) := width (amount N)+(if (template N).sense then 0 else 2)
def threshold (N : Nat) := 2*width (amount N)+Duel.budget N
def site (N : Nat) : Int := 1165+24732*↑(trials N)+288*↑(turns N)
def report (N : Nat) := ticks N+
  (1085+80163*trials N+954*turns N+4203*threshold N)+612+612

variable (d m n : Nat) (b : Bool)

theorem common :
    let s := station d m n
    let N := Offset.size (d+1) (m+n)
    s.ref=(template N).ref ∧ s.address=(template N).address ∧ s.age=(template N).age ∧
    s.ticks=ticks N ∧ s.point=site N ∧ second d m n+612=report N := by
  dsimp only
  rw [second,(geometry d m n).1,(geometry d m n).2,site,report,ticks,trials,turns,
    threshold,template,(recovery ..).1,(recovery ..).2,Nat.add_sub_cancel]
  dsimp only [station,plan,gate,ForwardLoom.Escort.Gate.ticks,ForwardLoom.Escort.Gate.sense]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rise (u : Nat) :
    detector.fires (run (code.row (raw (d+1) (n+1) n b)) u) ↔
      u=report (Offset.size (d+1) (2*n+1)) ∧ b=true := by
  rw [encoded,returnTime d _ _ _ (rising d n b),(common d (n+1) n).2.2.2.2.2,
    show n+1+n=2*n+1 by omega]

theorem fall (u : Nat) :
    detector.fires (run (code.row (raw (d+1) n n b)) u) ↔
      u=report (Offset.size (d+1) (2*n)) ∧ b=false := by
  rw [encoded,returnTime d _ _ _ (falling d n b),(common d n n).2.2.2.2.2,
    show n+n=2*n by omega]
  simp

end Rule30.SparseTag.Posting

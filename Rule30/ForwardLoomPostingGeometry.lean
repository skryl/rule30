import Rule30.ForwardLoomPostingWindow

/-! Absolute detector geometry and the signed score on all inputs.
All physical parameters use chronological length alone. -/
namespace Rule30.SparseTag.Posting
open Offset (width pair fields raw length central representative chosen center source)
open ForwardLoom.Balance (Station)
open ForwardLoom.Offset (word)
open ForwardLoom.Scale (detector flips stop)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (trials)

def stopAt (d m n : Nat) := stop (station d m n).tape (station d m n).threshold

variable (d m n : Nat) (b : Bool)

theorem shape :
    let s := station d m n
    trials s.tape=2*s.reserve+4*width (m+n)+4 ∧
    flips s.tape=width (m+n)+(if s.sense then 0 else 2) ∧
    s.threshold=2*width (m+n)+s.reserve := by
  dsimp only
  have g (w : ForwardLoom.Weave.Script) (n : Nat) :
      flips (ForwardLoom.Escort.guard n w)=flips w := by
    induction n with
    | zero => rfl
    | succ n h => exact h
  refine ⟨?_,?_,rfl⟩
  · rw [Station.tape,(ForwardLoom.Escort.balance _ true _).2,Gate.program,programEq,
      ForwardLoom.Escort.adjust,ForwardLoom.Escort.adjust]
    split <;> simp only [trials,(ForwardLoom.Offset.shape (pair m n)).1,Offset.count] <;> omega
  rw [Station.tape,g,Gate.program,programEq,ForwardLoom.Escort.adjust,ForwardLoom.Escort.adjust]
  split <;> simp only [flips,(ForwardLoom.Offset.shape (pair m n)).2,Offset.count] <;> omega

theorem geometry :
    let s := station d m n
    let r := 2*s.reserve+4*width (m+n)+4
    let g := width (m+n)+(if s.sense then 0 else 2)
    s.point=1165+24732*↑r+288*↑g ∧
    stopAt d m n=1085+80163*r+954*g+4203*(2*width (m+n)+s.reserve) := by
  dsimp only
  have f := ForwardLoom.Scale.layout (station d m n).tape (station d m n).threshold
  rw [(shape d m n).1,(shape d m n).2.1,(shape d m n).2.2] at f
  exact ⟨f.1,f.2.1⟩

def sampled := (station d m n).sample (entry d m n b)

theorem reading :
    let s := station d m n
    let x := run (start d m n b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.reserve+ForwardLoom.Weave.score (word (pair m n)) (sampled d m n b) := by
  dsimp only
  rw [start,Station.contact,Station.value,programEq,
    ForwardLoom.Escort.adjust_score,←Gate.answer,pulse]
  rfl

theorem register :
    let s := station d m n
    let x := run (start d m n b) s.ticks
    let a := sampled d m n b
    (ForwardLoom.Weave.score s.tape (x s.point):Int)-s.threshold=
      2*ForwardLoom.Balance.signed (!a) (2*((m:Int)+a.toNat-n-1)) := by
  dsimp only
  rw [reading,(shape d m n).2.2]
  have f := ForwardLoom.Offset.margin m n (sampled d m n b)
  omega

end Rule30.SparseTag.Posting

import Rule30.ForwardLoomLiftInterval

/-! Absolute detector geometry and the two physical events in
the zero-rank case. Nothing in the layout uses the signed rank. -/
namespace Rule30.SparseTag.Lift
open Books (charge)
open ForwardLoom.Balance (Station)
open ForwardLoom.Books (total word)
open ForwardLoom.Scale (detector flips stop)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (score trials)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

def stopAt (q : Nat) (xs : Line) := stop (station q xs).tape (station q xs).threshold

variable (q : Nat) (xs : Line) (b : Bool)

theorem shape :
    let s := station q xs
    trials s.tape=2*s.reserve+4*total 2 xs.length+1 ∧
    flips s.tape=xs.length+(if s.sense then 0 else 1) ∧
    s.threshold=ForwardLoom.Books.limit xs.length+s.reserve := by
  dsimp only
  have g (w : ForwardLoom.Weave.Script) (n : Nat) :
      flips (ForwardLoom.Escort.guard n w)=flips w := by
    induction n with
    | zero => rfl
    | succ n h => exact h
  refine ⟨?_,?_,rfl⟩
  · rw [Station.tape,(ForwardLoom.Escort.balance _ true _).2,Gate.program,
      ForwardLoom.Escort.adjust]
    split <;> simp only [trials,show (station q xs).work=word xs from rfl,
      (ForwardLoom.Books.shape xs).1] <;> omega
  rw [Station.tape,g,Gate.program,ForwardLoom.Escort.adjust]
  split <;> simp only [flips,show (station q xs).work=word xs from rfl,
    (ForwardLoom.Books.shape xs).2] <;> omega

theorem geometry :
    let s := station q xs
    let r := 2*s.reserve+4*total 2 xs.length+1
    let d := xs.length+(if s.sense then 0 else 1)
    s.point=1165+24732*↑r+288*↑d ∧
    stopAt q xs=1085+80163*r+954*d+4203*(ForwardLoom.Books.limit xs.length+s.reserve) := by
  dsimp only
  have f := ForwardLoom.Scale.layout (station q xs).tape (station q xs).threshold
  rw [(shape q xs).1,(shape q xs).2.1,(shape q xs).2.2] at f
  exact ⟨f.1,f.2.1⟩

theorem reading :
    let s := station q xs
    let x := run (start q xs b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.reserve+ForwardLoom.Weave.score (word xs) b := by
  dsimp only
  rw [start,Station.contact,Station.value]
  change _+ForwardLoom.Weave.score (word xs) ((gate q xs).answer (entry q xs b))=_
  rw [receives]

theorem equal (h : charge xs=0) :
    let s := station q xs
    let x := run (start q xs b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.threshold+b.toNat := by
  dsimp only
  rw [reading,(shape q xs).2.2]
  have f := ForwardLoom.Books.tally xs b
  rw [h,show ∀ a,ForwardLoom.Balance.signed a 0=0 by intro a;cases a <;> rfl] at f
  omega

end Rule30.SparseTag.Lift

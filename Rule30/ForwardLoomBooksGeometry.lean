import Rule30.ForwardLoomBooksTiming

/-! Absolute detector geometry and the two physical events in
the zero-rank case. Nothing in the layout uses the signed rank. -/
namespace Rule30.SparseTag.Books
open ForwardLoom.Balance (Station)
open ForwardLoom.Books (total word)
open ForwardLoom.Scale (detector flips stop)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (score trials)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

def stopAt (xs : Line) (z : Nat) := stop (station xs z).tape (station xs z).threshold

variable (xs : Line) (z : Nat) (b : Bool)

theorem shape :
    let s := station xs z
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
    split <;> simp only [trials,show (station xs z).work=word xs from rfl,
      (ForwardLoom.Books.shape xs).1] <;> omega
  rw [Station.tape,g,Gate.program,ForwardLoom.Escort.adjust]
  split <;> simp only [flips,show (station xs z).work=word xs from rfl,
    (ForwardLoom.Books.shape xs).2] <;> omega

theorem geometry :
    let s := station xs z
    let r := 2*s.reserve+4*total 2 xs.length+1
    let d := xs.length+(if s.sense then 0 else 1)
    s.point=1165+24732*↑r+288*↑d ∧
    stopAt xs z=1085+80163*r+954*d+4203*(ForwardLoom.Books.limit xs.length+s.reserve) := by
  dsimp only
  have f := ForwardLoom.Scale.layout (station xs z).tape (station xs z).threshold
  rw [(shape xs z).1,(shape xs z).2.1,(shape xs z).2.2] at f
  exact ⟨f.1,f.2.1⟩

theorem reserve :
    (station xs (age xs)).reserve=Duel.budget (size xs) := Nat.max_eq_left (bound xs)

theorem measured :
    let s := station xs (age xs)
    let x := run (start xs (age xs) b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.reserve+ForwardLoom.Weave.score (word xs) b := by
  dsimp only
  rw [start,Station.contact,Station.value]
  change _+ForwardLoom.Weave.score (word xs) ((gate xs (age xs)).answer (entry xs b))=_
  rw [receives]

theorem equal (h : charge xs=0) :
    let s := station xs (age xs)
    let x := run (start xs (age xs) b) s.ticks
    ForwardLoom.Weave.score s.tape (x s.point)=s.threshold+b.toNat := by
  dsimp only
  rw [measured,(shape xs _).2.2]
  have f := ForwardLoom.Books.tally xs b
  rw [h,show ∀ a,ForwardLoom.Balance.signed a 0=0 by intro a;cases a <;> rfl] at f
  omega

end Rule30.SparseTag.Books

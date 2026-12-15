import Rule30.ForwardLoomSelectHistory

/-! Absolute detector geometry and the two physical events in
the zero-rank case. Nothing in the layout uses the signed rank. -/
namespace Rule30.SparseTag.Select
open ForwardLoom.Balance (Station)
open ForwardLoom.Select (word)
open ForwardLoom.Books (total main)
open ForwardLoom.Scale (detector flips stop)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (score trials)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

def stopAt (q : Nat) (xs : Line) := stop (station q xs).tape (station q xs).threshold

variable (q : Nat) (xs : Line) (b : Bool)

theorem shape :
    let s := station q xs
    trials s.tape=2*s.reserve+4*total 4 xs.length+4 ∧
    flips s.tape=xs.length+(if s.sense then 0 else 1) ∧
    s.threshold=ForwardLoom.Select.limit xs.length+s.reserve := by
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
      (ForwardLoom.Select.shape xs).1] <;> omega
  rw [Station.tape,g,Gate.program,ForwardLoom.Escort.adjust]
  split <;> simp only [flips,show (station q xs).work=word xs from rfl,
    (ForwardLoom.Select.shape xs).2] <;> omega

theorem geometry :
    let s := station q xs
    let r := 2*s.reserve+4*total 4 xs.length+4
    let d := xs.length+(if s.sense then 0 else 1)
    s.point=1165+24732*↑r+288*↑d ∧
    stopAt q xs=1085+80163*r+954*d+4203*(ForwardLoom.Select.limit xs.length+s.reserve) := by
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

theorem register :
    let s := station q xs
    let x := run (start q xs b) s.ticks
    (ForwardLoom.Weave.score s.tape (x s.point):Int)-s.threshold=
      2*ForwardLoom.Balance.signed (ForwardLoom.Weave.value (main 4 1 xs) b) (charge xs b) := by
  dsimp only
  rw [reading,(shape q xs).2.2]
  have f := ForwardLoom.Select.tally xs b
  omega

theorem exactField (m n : Nat) :
    charge (field m n) b=(m:Int)+2*↑b.toNat-n-1 := by
  have h : Books.push 1 (opening b) (body m n)=rank (row (body m n) b) := by
    have e := Books.stretch 1 (opening b) (body m n)
    rw [Int.natCast_one,Int.one_mul,Int.one_mul] at e
    rw [e]
    cases b <;> rfl
  obtain ⟨k,_,e⟩ := Books.packed (by decide : 1≤4) (show Books.Small 4 (opening b)
    by cases b <;> unfold Books.Small opening <;> decide) (body m n) []
  rw [field,charge,Books.body,Books.suffix,e,Books.account,h,position]

theorem turned (m n : Nat) :
    ForwardLoom.Weave.value (main 4 1 (field m n)) b=(!b) := by
  have g (r : Nat) (u : Line) (a : Nat) (s : Bool) :
      ∃ v,ForwardLoom.Weave.value (main a 1 (letters (units r)++u)) s=
        ForwardLoom.Weave.value (main v 1 u) s := by
    induction r generalizing a with
    | zero => exact ⟨a,rfl⟩
    | succ r ih =>
      rw [show letters (units (r+1))=some true::letters (units r) from rfl,
        List.cons_append,main,(ForwardLoom.Books.checking ..).2]
      exact ih _
  rw [show field m n=letters (units m)++(some false::(letters (units n)++[])) by
    simp [field,Books.body,Books.suffix,body,letters]]
  obtain ⟨v,e⟩ := g m (some false::(letters (units n)++[])) 4 b
  rw [e,main,(ForwardLoom.Books.checking ..).2,ForwardLoom.Weave.value,
    ForwardLoom.Weave.update]
  obtain ⟨k,l⟩ := g n [] (2*v) (!b)
  rw [l];rfl

end Rule30.SparseTag.Select

import Rule30.QueueVetoClashDig

/-! Local identities for two paired timer shapes. All checks are
kernel reductions of the ordinary five-rule FIFO. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192

theorem shape (p : Bool × Bool) :
    (primary p).length=120 ∧ (backing p).length=180 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem headOne (p : Bool × Bool) : Step (nums (primary p)) (headBlock p) 160 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem tailOne (p : Bool × Bool) : Step (nums (backing p)) (tailBlock p) 260 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem headTwo (p : Bool × Bool) :
    Step (headBlock p) (many 1 (5*(p.1 != p.2).toNat))
      (10+20*(p.1 != p.2).toNat) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem tailTwo (p : Bool × Bool) :
    Step (tailBlock p) (many 3 (5*(p.1==p.2).toNat))
      (20+20*(p.1==p.2).toNat) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem markOne : Step (nums marker) packet 150 := ⟨rfl,rfl⟩
theorem markTwo : Step packet (many 3 5) 35 := ⟨rfl,rfl⟩

theorem quietOne : Step (nums (chunk true)) [3] 10 := ⟨rfl,rfl⟩

theorem silent (n : Nat) : children (many 3 n)=low n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [many,List.replicate_succ,←many,ForwardLoom.Bobbin.Fifo.children,
      List.flatMap_cons,←ForwardLoom.Bobbin.Fifo.children,ih]
    rfl

theorem quietTwo (n : Nat) : Step (many 3 (5*n)) [] (5*n) := by
  have z : Step (many 3 5) [] 5 := ⟨rfl,rfl⟩
  have g := z.manySteps n
  rw [copies] at g
  have e : rep ([] : Tape) n=[] := by
    clear g
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,ih];rfl
  rwa [e] at g

theorem runOn (n : Nat) :
    Step (many 1 n) (many 2 n) (5*n) ∧ Step (many 2 n) (many 1 n) (5*n) := by
  have a : Step (many 1 1) (many 2 1) 5 := ⟨rfl,rfl⟩
  have b : Step (many 2 1) (many 1 1) 5 := ⟨rfl,rfl⟩
  simpa only [copies,Nat.one_mul] using And.intro (a.manySteps n) (b.manySteps n)

end Rule30.QueueVeto.Clash

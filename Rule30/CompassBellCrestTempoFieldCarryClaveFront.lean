import Rule30.CompassBellCrestTempoFieldCarryClaveWindow

/-! Every physical selector and its selected operand are adjacent actual compiled heads. The first 11 at the front has a unique exact date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


open Rule30.Plan (Target)
variable {r : Nat → Row} {w : Word} {i j t : Nat}

theorem arrival (p : Target) (u : Word) (t : Nat) :
    arrives (Siren.start p u) t ↔ ∃i,Siren.First p (CTS.initial p.prog u) i ∧
      t=4*(i+(Siren.after (CTS.initial p.prog u) i).tape.length)+1 := by
  constructor
  · intro a
    have h : Halts CTS.next p.marked (CTS.initial p.prog u) := by
      apply (Siren.detects _ _).mpr
      obtain ⟨v,g⟩ := a.1
      exact ⟨t,(Siren.test _).mpr ⟨[],v,g⟩⟩
    obtain ⟨i,g⟩ := (Siren.earliest _ _).mp h
    have b := firstPair _ _ _ g
    refine ⟨i,g,?_⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => a.2 _ l b.1))
      (Nat.le_of_not_gt (fun l => b.2 _ l a.1))
  rintro ⟨_,g,rfl⟩
  exact firstPair _ _ _ g

theorem exactDate (w : Word) (t : Nat) :
    arrives (compiled w) t ↔ ∃j,t=contact w j ∧ First w j := by
  constructor
  · intro h
    obtain ⟨i,f,a⟩ := (arrival _ _ t).mp h
    have k : marked (go (begin w) i) := (marking _).mp f.1
    obtain ⟨j,rfl,_⟩ := (occurrence _ _).mp k
    change t=4*(event w j+(go (begin w) (event w j)).tape.length)+1 at a
    rw [resident] at a
    refine ⟨j,by unfold contact start event at *;omega,?_⟩
    exact (firstMark _ _).mpr ⟨k,fun k l q => f.2 k l ((marking _).mpr q)⟩
  rintro ⟨j,rfl,f⟩
  exact firstFront f

def Match (r : Nat → Row) (t : Nat) (w : Word) (i : Nat) :=
  shot r t ∧ (Siren.after (compiled w) i).tape.head?=some (selector r t) ∧
    (Siren.after (compiled w) (i+1)).tape.head?=some (operand r t)

theorem matching {a b : Bool} (h : Earlier w j) (p : Read r t a b)
    (g : i+1<36) (x : (frame (symbol w j))[i]?=some a)
    (y : (frame (symbol w j))[i+1]?=some b) : Match r t w (start w j+i) := by
  obtain ⟨z,e⟩ := window h
  have c : (frame (symbol w j)).length=36 := rfl
  rw [Match,operand,selector,p.2.1,p.2.2,Nat.add_assoc,Siren.add,Siren.add _ (start w j)]
  exact ⟨p.1,(readHead _ _ _ e i (by omega)).trans x,(readHead _ _ _ e (i+1) (by omega)).trans y⟩

theorem Driven.contacts (g : Driven r w) (h : Earlier w j) :
    Match r (14*j) w (start w j+3) ∧ Match r (14*j+5) w (start w j+8) ∧
      Match r (tick j) w (contact w j) :=
  ⟨matching h (g.low h) (by decide) rfl rfl,
    matching h (g.high h) (by decide) rfl rfl,
    matching (i:=33) h (g.final h) (by decide) rfl rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave

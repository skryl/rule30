import Rule30.CompassBellApertureSevenAnchorRun
import Rule30.CompassBellApertureSevenDuetCircuit

/-!
A single cyclic tag table marks on exactly the yes instances of
every programmable two-input installation. On negative instances
its tape never empties and its marked instruction never executes.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open FeedRail
open PairGate (Gate eval)

theorem supported (N : Nat) (g : Gate) (a b : Bool) :
    Support (Duet.initial N g a b) (Duet.size N) (N+71) := by
  constructor
  · unfold Duet.size;omega
  · intro i
    rw [shift,show (-↑i-↑(Duet.size N):Int)= -↑(i+Duet.size N:Nat) by omega,
      Duet.initial,paste,if_pos (by omega),
      show (- -↑(i+Duet.size N:Nat):Int).toNat=i+Duet.size N by omega]
    exact Duet.tail (Duet.time N) 0 g i
  intro i p
  rw [Duet.initial,paste,if_neg (by omega)]
  exact Duet.outside _ _ _ _ (by omega)

theorem running {s : Row} {L R : Nat} (h : Support s L R)
    (q : ¬alarm.eventually s) (n : Nat) : ¬CTS.halted (iterateSource CTS.next (begin s L R) n) := by
  obtain ⟨r,x,l,p,_⟩ := track h n (fun i _ v => q ⟨i,v⟩)
  intro empty
  have after (j : Nat) : CTS.halted (iterateSource CTS.next (begin s L R) (n+j)) := by
    induction j with
    | zero => exact empty
    | succ j ih =>
      have e (i : Nat) (c : CTS.Config table.program) :
          iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
        induction i generalizing c with
        | zero => rfl
        | succ i hi => exact hi (CTS.next c)
      rw [←Nat.add_assoc,e]
      unfold CTS.halted at ih ⊢
      rw [CTS.next,ih]
      exact ih
  have z := after (r-n)
  rw [Nat.add_sub_of_le l] at z
  have e := p.arrive 0
  rw [Nat.add_zero] at e
  rw [e] at z
  change table.encode (frame L R n x)=[] at z
  simp [frame,Scan.board,Scan.first,Tag.Table.encode,Tag.Table.token] at z

def configuration (N : Nat) (g : Gate) (a b : Bool) :=
  begin (Duet.initial N g a b) (Duet.size N) (N+71)

def positive (N : Nat) (g : Gate) (a b : Bool) :=
  Halts CTS.next target.marked (configuration N g a b)

theorem active (N : Nat) (g : Gate) (a b : Bool) :
    alarm.eventually ((Duet.install N g).row [a,b]) ↔ positive N g a b := by
  rw [Duet.wired]
  exact Anchor.exact (supported N g a b)

theorem answer {s : Row} {t : Nat} {u : Bool} (h : Result s u t) :
    alarm.eventually s ↔ u=true := by
  cases u
  · exact iff_of_false h (by decide)
  exact iff_of_true ⟨t,h.1⟩ rfl

theorem every (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ N a b,
      Result ((Duet.install N g).row [a,b]) (p a b) (Duet.time N+49) ∧
      (positive N g a b ↔ p a b=true) ∧
      (p a b=false → ∀ i,¬CTS.halted (iterateSource CTS.next (configuration N g a b) i)) := by
  obtain ⟨g,h⟩ := Duet.every p
  refine ⟨g,?_⟩
  intro N a b
  have e := (h N a b).1
  refine ⟨e,(active N g a b).symm.trans (answer e),?_⟩
  intro u
  apply running (supported N g a b)
  rw [Duet.wired,u] at e
  exact e

def rawLine (N : Nat) (g : Gate) (a b : Bool) : Scan.Line := fun i =>
  if i=Duet.size N+15*N+107 then Scan.binary a false
  else if i=Duet.size N+15*N+120 then Scan.binary b false
  else initialLine (Duet.initial N g false false) (Duet.size N) i

theorem literalLine (N : Nat) (g : Gate) (a b : Bool) :
    initialLine (Duet.initial N g a b) (Duet.size N)=rawLine N g a b := by
  funext i
  rw [rawLine,initialLine]
  obtain ⟨p,q⟩ := Duet.inputsAt N g a b
  unfold Duet.atA at p
  unfold Duet.atB at q
  split
  · rw [show (↑i-↑(Duet.size N):Int)=15*N+107 by omega,p,label,decide_eq_false (by omega)]
  split
  · rw [show (↑i-↑(Duet.size N):Int)=15*N+120 by omega,q,label,decide_eq_false (by omega)]
  rw [Duet.fixedElsewhere _ _ _ _ _ (by unfold Duet.atA;omega) (by unfold Duet.atB;omega)]
  rfl

theorem binaryTape (N : Nat) (g : Gate) (a b : Bool) :
    (configuration N g a b).tape=
      table.encode (frame (Duet.size N) (N+71) 0 (rawLine N g a b)) := by
  rw [←literalLine]
  rfl

end Rule30.Watched.Control.Seven.Edge.Anchor

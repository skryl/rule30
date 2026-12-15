import Rule30.ForwardBellState

/-!
Ordinary time advances through every probe, scan and return. Each
column is available before the next command begins, even if it is
read in parallel with the first hop of a scan.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Pulse (Word)
open CTS (initial next Config)
open ForwardTandem (Film)
open ForwardLocal (Home)
open Duet (slot Slot)
open Ruler (frame)

def film (r : Row) : Film := fun t => frame r (32*t)

theorem installed (p : Target) (z : Nat) (w : Word) :
    Traces (film ((code p z).row w)) (launch p z 0 w) := by
  intro t
  rw [film,encoded,row,HeadPilot.advance]

theorem prepared (p : Target) (z : Nat) (w : Word) :
    Active (launch p z 0 w) z (slot p 0) (source 1) (initial p.prog w) := by
  refine ⟨⟨⟨?_,Nat.zero_le _⟩,by simp [source]⟩,0,?_,rfl,rfl⟩
  · exact Nat.succ_pos _
  exact Fin.ext (by simp [initial,phase])

variable {L : Film} {z t : Nat} {x y : Lane} {a : Position} {p : Target}
  {i : Slot p} {u : Int} {w : Word} {b : Bool}

theorem Write.forward (g : Write L z i b a u t) : now a<32*t := by
  obtain ⟨_,_,_,_,s,k,_,_,_,_,h⟩ := g
  have le {v j m l} (d : Home v j m l) : j≤l := by
    induction d with
    | stop => exact Nat.le_refl _
    | tick _ _ ih => omega
  have := le h
  have := s.forward
  have := (moves k).2.2
  omega

theorem Emit.forward (g : Emit L z i w x y) : now x.pos≤now y.pos := by
  induction g with
  | done => exact Nat.le_refl _
  | put k _ ih => exact Nat.le_trans (Nat.le_of_lt k.forward) ih

theorem Command.forward (g : Command L z i x y) : now x.pos+32≤now y.pos := by
  obtain ⟨_,_,_,h,k⟩ := g
  exact Nat.le_trans h.1.moves.2 k.forward

def readAt (i : Slot p) (x : Lane) := now x.pos+Trio.wait i.odd x.pos.h

theorem Command.after (g : Command L z i x y) : readAt i x+3<now y.pos := by
  have := g.forward
  have := Trio.short i.odd x.pos.h
  unfold readAt
  omega

inductive Visit (p : Target) (z : Nat) (r : Row) : Nat → Slot p → Lane → Prop
  | start : Visit p z r 0 (slot p 0) (source 1)
  | next {n i x y} : Visit p z r n i x → Command (film r) z i x y →
      Visit p z r (n+1) i.next y

variable {n : Nat}

theorem Visit.state (g : Visit p z ((code p z).row w) n i x) :
    Active (launch p z 0 w) z i x (iterateSource CTS.next (initial p.prog w) n) := by
  induction g with
  | start => exact prepared ..
  | next _ k ih =>
    have e (c : Config p.prog) (j : Nat) :
        iterateSource CTS.next c (j+1)=CTS.next (iterateSource CTS.next c j) := by
      induction j generalizing c with
      | zero => rfl
      | succ j h => exact h _
    rw [e]
    exact ih.advance (installed p z w) k

theorem Visit.status (g : Visit p z ((code p z).row w) n i x) :
    let c := iterateSource CTS.next (initial p.prog w) n
    Trio.line ((code p z).row w) (readAt i x)=
      Trio.status (decide (c.phase=p.mark)) c.tape.head? := by
  exact (sampled ((code p z).row w) i x.pos).1.symm.trans (g.state.seen (installed p z w))

end Rule30.Rotor.Front.Pair.Compass.Bell.Route

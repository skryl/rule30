import Rule30.CompassBellApertureSevenSoundPortRivetAbacusWrite

/-! After the last generated zero the two possible singletons
lead to the first empty tape or to a cycle of period seven. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal)

def turn (m j : Nat) := finish m+7*j
def loop : Nat → Word
  | 0 | 4 => [false,false,true]
  | 1 | 5 => [false,true]
  | _ => [true]

variable {p : Data} {w : Word} {i j k r : Nat}

theorem persists (h : CTS.halted (current p w i)) (l : i≤k) :
    CTS.halted (current p w k) := by
  obtain ⟨s,rfl⟩ : ∃s : Nat,k=i+s := ⟨k-i,by omega⟩
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [←Nat.add_assoc,add _ _ _ 1]
    change CTS.halted (CTS.next _)
    unfold CTS.next
    rw [show (current p w (i+s)).tape=[] from ih (by omega)]
    exact ih (by omega)

theorem early (p : Data) (w : Word) (h : Good w.length) (l : k<finish w.length) :
    ¬CTS.halted (current p w k) := by
  intro e
  have f := persists e (k:=release w.length+w.length) (by unfold finish at l;omega)
  rw [singleton _ _ h] at f
  contradiction

theorem terminal (h : Good w.length) (e : unequal p=true) :
    CTS.halted (current p w (finish w.length)) ∧
      ∀i<finish w.length,¬CTS.halted (current p w i) := by
  refine ⟨?_,fun _ l=>early _ _ h l⟩
  rw [finish,add _ _ _ 1,singleton _ _ h,payload,e]
  rfl

theorem cycleStart (h : Good w.length) (e : unequal p=false) (j : Nat) :
    current p w (turn w.length j)=cfg 0 [false,false,true] := by
  induction j with
  | zero =>
    rw [turn,show 7*0=0 by decide,Nat.add_zero,finish,add _ _ _ 1,singleton _ _ h,payload,e]
    rfl
  | succ j ih =>
    rw [show turn w.length (j+1)=turn w.length j+7 by unfold turn;omega,
      add _ _ _ 7,ih]
    rfl

theorem cycle (h : Good w.length) (e : unequal p=false) (j : Nat) (l : r<7) :
    (current p w (turn w.length j+r)).tape=loop r := by
  rw [add,cycleStart h e]
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega with
    q|q|q|q|q|q|q <;> rw [q] <;> rfl

theorem continuing (h : Good w.length) (e : unequal p=false) (k : Nat) :
    ¬CTS.halted (current p w k) := by
  intro v
  have f := persists v (k:=turn w.length k) (by unfold turn;omega)
  rw [cycleStart h e k] at f
  contradiction

theorem outcome (p : Data) (w : Word) (h : Good w.length) :
    halt p w ↔ unequal p=true := by
  constructor
  · rintro ⟨k,z⟩
    cases e : unequal p with
    | false => exact False.elim (continuing h e k z)
    | true => rfl
  exact fun e=>⟨_,(terminal h e).1⟩

theorem replace (p : Data) (w : Word) (h : Good w.length)
    (l : j≤w.length) (q : Data) (t : Nat) :
    current q w (release w.length+j+t)=
      iterateSource CTS.next (cfg (6+j) (hold (w.length-j) (payload q))) t ∧
    current p w (release w.length+j)=cfg (6+j) (hold (w.length-j) (payload p)) := by
  have a := h.1
  rw [add _ _ _ t,body _ _ (by omega) l,body _ _ (by omega) l]
  exact ⟨rfl,rfl⟩

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet

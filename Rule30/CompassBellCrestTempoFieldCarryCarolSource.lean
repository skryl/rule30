import Rule30.CompassBellCrestTempoFieldCarryCarolControls

/-! Every phase-five source pop has its own slot, including all writing steps and the infinite tail. The input mapping uses only the source length and individual literal letters. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Flare.Carry
open Rotor.Front.Pair.Compass

def stage (j : Nat) := 8*j+5
def writerCount (w : Word) := w.length+1
def controls (w : Word) (j : Nat) :=
  if j<writerCount w then false else Clave.symbol w (j-writerCount w)

variable {j i : Nat} {w : Word}

theorem calendar (j : Nat) : time j=182+26*stage j := by
  unfold time epoch slot stage;omega

theorem writerSize (u : Word) : (u.flatMap Clave.writer).length=8*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (Clave.writer a).length=8 by rfl]
    omega

theorem writerHead (u : Word) (j : Nat) (l : j<u.length) :
    (u.flatMap Clave.writer)[stage j]?=some false := by
  induction u generalizing j with
  | nil => simp at l
  | cons a u ih =>
    rw [List.length_cons] at l
    cases j with
    | zero => rfl
    | succ j =>
      have e : (Clave.writer a).length=8 := rfl
      rw [List.flatMap_cons,List.getElem?_append_right (by unfold stage;omega),
        show stage (j+1)-(Clave.writer a).length=stage j by unfold stage;omega]
      exact ih j (by omega)

theorem event (w : Word) (j : Nat) : stage (writerCount w+j)=Clave.event w j := by
  unfold stage writerCount Clave.event Clave.turn Clave.makes
  rw [List.length_cons];omega

theorem pop (w : Word) (j : Nat) :
    let y := Clave.go (Clave.begin w) (stage j)
    y.phase.val=5 ∧ y.tape.head?=some (controls w j) := by
  dsimp only
  by_cases h : j<writerCount w
  · have a := Clave.head 0 ((false::w).flatMap Clave.writer) [] (stage j)
      (by rw [writerSize,List.length_cons];unfold stage writerCount at *;omega)
    rw [List.append_nil,Nat.zero_add,show stage j%8=5 by unfold stage;omega,
      writerHead _ _ (by rw [List.length_cons];exact h)] at a
    rw [controls,if_pos h]
    exact a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [controls,if_neg h,Nat.add_sub_cancel_left,event]
  exact Clave.heads _ _ 5 (by decide)

theorem test (w : Word) (i : Nat) :
    Clave.marked (Clave.go (Clave.begin w) i) ↔ ∃ j,i=stage j ∧ controls w j=true := by
  constructor
  · intro a
    obtain ⟨k,rfl,b⟩ := (Clave.occurrence _ _).mp a
    exact ⟨writerCount w+k,(event _ _).symm,
      by rw [controls,if_neg (by omega),Nat.add_sub_cancel_left];exact b⟩
  rintro ⟨j,rfl,q⟩
  exact ⟨(pop _ _).1,by rw [(pop _ _).2,q]⟩

theorem first (w : Word) (j : Nat) :
    Leads (controls w) j ↔
    Siren.First Clave.target (CTS.initial Clave.target.prog (Clave.input w)) (stage j) := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨(Clave.marking _).mpr ((test _ _).mpr ⟨j,rfl,q⟩),?_⟩
    intro i l a
    obtain ⟨k,rfl,c⟩ := (test w i).mp ((Clave.marking _).mp a)
    rw [p k (by unfold stage at l;omega)] at c;contradiction
  rintro ⟨a,b⟩
  have q := (Clave.marking _).mp a
  refine ⟨?_,?_⟩
  · intro i l
    apply Bool.eq_false_iff.mpr
    exact fun g => b _ (by unfold stage;omega) ((Clave.marking _).mpr
      ((test w (stage i)).mpr ⟨i,rfl,g⟩))
  obtain ⟨k,e,c⟩ := (test w (stage j)).mp q
  rwa [show j=k by unfold stage at e;omega]

end Rule30.ForwardLoom.Carol

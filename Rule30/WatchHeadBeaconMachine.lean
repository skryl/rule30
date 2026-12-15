import Rule30.WatchHeadBeaconInstall

/-!
Two independent appendant tables and an active word define a
four-entry cyclic tag program. The simulated program can be
made independent of the word by using identical banks.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadEmitter (Book catalog deck)
open CTS (Program Config halted)
open Ruler (frame)

def machine (p : Book) (z : Word) : Program where
  size := 4
  positive := by decide
  rules := fun i => p.code (key z (p.mask.val.testBit i.val)) i

def State {p : Book} {z : Word} (v : Config (machine p z)) (x : Row) (B : Nat) : Prop :=
  0<z.length ∧ Span.covers x B ∧ ∃ j,v.phase.val=j%4 ∧ x=state z (catalog p []) j v.tape

def Marked (p : Book) {z : Word} (v : Config (machine p z)) :=
  v.phase.val=p.mark.val ∧ v.tape.head?=some true

theorem init (p : Book) (f : Word → Word) (u : Word) (a : 0<(f u).length) :
    State (CTS.initial (machine p (f u)) u) ((encoding p f).row u) (bound (f u) u) :=
  ⟨a,covered p f u,0,rfl,installed p f u⟩

theorem controls {p : Book} {z : Word} {v : Config (machine p z)} {x : Row} {B : Nat}
    (h : State v x B) :
    (x 12=true ↔ halted v) ∧ (HeadEmitter.markedAt x=true ↔ Marked p v) ∧
      (x 202=true ↔ v.tape.head?=some true) := by
  obtain ⟨_,_,j,g,rfl⟩ := h
  rw [HeadEmitter.markedAt,alarm,decide_eq_true_iff,Marked,g]
  refine ⟨?_,and_comm,?_⟩
  · rw [state,empty,halted]
    simp
  change (HeadRom.signals (row z (deck (catalog p [])) j v.tape)).2.2=true ↔ _
  rw [wires];simp

theorem liveStep {p : Book} {z : Word} {v : Config (machine p z)} {x : Row} {B : Nat}
    (h : State v x B) (l : ¬halted v) : ∃ t,eventAt x B t=true := by
  obtain ⟨a,c,j,_,rfl⟩ := h
  cases e : v.tape with
  | nil => exact False.elim (l e)
  | cons b w =>
    rw [e] at c
    exact ⟨_,(unique _ _ _ _ _ a c _).mpr rfl⟩

theorem positive {p : Book} {z : Word} {v : Config (machine p z)} {x : Row} {B t : Nat}
    (h : State v x B) (e : eventAt x B t=true) : 32≤t := by
  obtain ⟨a,c,j,_,rfl⟩ := h
  cases f : v.tape with
  | nil => exact False.elim ((progress _ _ _ _ e) f)
  | cons b w =>
    rw [f] at c e
    rw [(unique _ _ _ _ _ a c _).mp e]
    exact (enough ..).1

theorem nextState {p : Book} {z : Word} {v : Config (machine p z)} {x : Row} {B t : Nat}
    (h : State v x B) (e : eventAt x B t=true) : State (CTS.next v) (frame x t) (B+2*t) := by
  obtain ⟨a,c,j,g,rfl⟩ := h
  refine ⟨a,Span.widened c t,?_⟩
  cases v with
  | mk i w =>
    dsimp only at g c e ⊢
    cases w with
    | nil => exact False.elim ((progress _ _ _ _ e) rfl)
    | cons b w =>
      rw [(unique _ _ _ _ _ a c _).mp e,transition]
      refine ⟨j+1,?_,?_⟩
      · change (i.val+1)%4=(j+1)%4
        rw [g,Nat.mod_add_mod]
      have d : (⟨(j%4)%4,by omega⟩ : Fin 4)=i := by
        apply Fin.ext
        dsimp only
        rw [g,Nat.mod_mod]
      cases b
      · simp [CTS.next,output,HeadRom.emit]
      simp only [output,HeadRom.emit,List.head?_cons,if_pos rfl,bank,HeadEmitter.signal,
        HeadEmitter.source,catalog,CTS.next,machine,d,g,if_true]

end Rule30.HeadBeacon

import Rule30.WatchHeadEmitterLoad

/-!
With the physical program bit fixed, the two-bank device
implements a conventional four-entry cyclic tag program at
the externally recognized return times.
-/
namespace Rule30.HeadEmitter
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Config initial halted next)

def State {p : Book} {c : Bool} (u : Word) (v : Config (machine p c)) (x : Row) : Prop :=
  ∃ j,v.phase.val=j%4 ∧ x=state c (catalog p u) j v.tape

def Marked (p : Book) {c : Bool} (v : Config (machine p c)) :=
  v.phase.val=p.mark.val ∧ v.tape.head?=some true

def markedAt (x : Row) := HeadRom.read (channel false x) 0

theorem init (p : Book) (f : Word → Bool) (u : Word) :
    State u (initial (machine p (f u)) u) ((encoding p f).row u) :=
  ⟨0,rfl,input p f u⟩

theorem controls {p : Book} {c : Bool} {u : Word} {v : Config (machine p c)} {x : Row}
    (h : State u v x) :
    (x 12=true ↔ halted v) ∧ (markedAt x=true ↔ Marked p v) ∧
      (x 202=true ↔ v.tape.head?=some true) := by
  obtain ⟨j,g,rfl⟩ := h
  rw [markedAt,alarm,decide_eq_true_iff,Marked,g]
  refine ⟨?_,and_comm,?_⟩
  · rw [state,empty,halted]
    simp
  rw [state,row,live,upper _ _ _ _ (by decide)]
  have a := HeadRom.wires (deck (catalog p u)) j v.tape
  change (HeadRom.signals (HeadRom.row (deck (catalog p u)) j v.tape)).2.2=true ↔ _
  rw [a];simp

theorem liveStep {p : Book} {c : Bool} {u : Word} {v : Config (machine p c)} {x : Row}
    (h : State u v x) (l : ¬halted v) : ∃ t,eventAt x t=true := by
  obtain ⟨j,_,rfl⟩ := h
  cases e : v.tape with
  | nil => exact False.elim (l e)
  | cons b w => exact ⟨_,(unique ..).mpr rfl⟩

theorem positive {p : Book} {c : Bool} {u : Word} {v : Config (machine p c)} {x : Row}
    (h : State u v x) {t : Nat} (e : eventAt x t=true) : 0<t := by
  obtain ⟨j,_,rfl⟩ := h
  exact (progress _ _ _ _ e).1

theorem nextState {p : Book} {c : Bool} {u : Word} {v : Config (machine p c)} {x : Row}
    (h : State u v x) {t : Nat} (a : eventAt x t=true) : State u (next v) (after x t) := by
  obtain ⟨j,g,rfl⟩ := h
  cases v with
  | mk i w =>
    dsimp only at g a ⊢
    cases w with
    | nil => exact False.elim ((progress _ _ _ _ a).2 rfl)
    | cons b w =>
      rw [unique] at a
      rw [a,transition]
      refine ⟨j+1,?_,?_⟩
      · change (i.val+1)%4=(j+1)%4
        rw [g,Nat.mod_add_mod]
      have z : (⟨(j%4)%4,by omega⟩ : Fin 4)=i := by
        apply Fin.ext
        dsimp only
        rw [g,Nat.mod_mod]
      cases b
      · simp [next,output,HeadRom.emit]
      simp only [output,HeadRom.emit,List.head?_cons,if_pos rfl,bank,signal,source,catalog,
        next,machine,z,g,if_true]

end Rule30.HeadEmitter

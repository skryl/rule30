import Rule30.TrackChimeFrostGridPass

/-! Site zero has a single stationary detector on the product
alphabet. Suppressing all binary inputs makes the same auxiliary
initialization silent. -/
namespace Rule30.TrackChime.Frost.Grid
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

def heard {p : CTS.Program} (a : Tile p) :=
  match a.letter with
  | none => false
  | some m => m.2

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem fixed (t : Nat) : heard (inRow p w t 0)=listen p w t := by
  by_cases l : t%2=0
  · have r := (plane p w (t/2) (t/2)).2
    rw [show t/2+t/2=t by omega,Int.sub_self] at r
    rw [heard,r,listen,decide_eq_true l]
    rfl
  rw [heard,absent _ _ _ _ (.inr (by omega)),listen,decide_eq_false l]
  rfl

theorem result :
    (∃t,heard (inRow p w t 0)=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [fixed,Frost.result]

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ heard (inRow p w t 0)=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [fixed,Frost.repeated]

variable {p : CTS.Program}

theorem noContact (s : Bank p) (m : Mail p) (h : m.2=false) :
    (cross s m false false).2.2=false := by
  have f (c : Slate.Cell p) (v : Slate.Message p) : (Slate.advance c v false).2.2=false := by
    exact Bool.eq_false_iff.mpr (fun r => by have e := raised _ _ _ r;simp at e)
  simp only [cross,f,h]
  rfl

theorem disabled (l c r : Tile p) (a : c.bit=false) (b : r.bit=false)
    (h : heard r=false) : heard (rule l c r)=false := by
  cases v : l.tip with
  | true => simp [rule,heard,deliver,v]
  | false =>
    cases z : r.letter with
    | none => simp [rule,heard,deliver,v,z]
    | some m =>
      rw [heard,z] at h
      simp only [rule,heard,deliver,v,z,a,b,Bool.false_eq_true,if_false]
      exact noContact _ m h

def mute (x : Int → Tile p) : Int → Tile p := fun i => {x i with bit := false}

theorem quiet (x : Int → Tile p) (g : ∀i,heard (x i)=false) (t : Nat) (i : Int) :
    (evolve (mute x) t i).bit=false ∧ heard (evolve (mute x) t i)=false := by
  induction t generalizing i with
  | zero => exact ⟨rfl,g i⟩
  | succ t ih =>
    rw [evolve]
    exact ⟨by simp only [rule,(ih _).1];rfl,disabled _ _ _ (ih _).1 (ih _).1 (ih _).2⟩

theorem contrast (p : CTS.Program) (w : Word) (t : Nat) (i : Int) :
    heard (evolve (mute (seed p w)) t i)=false := by
  refine (quiet _ (fun j => ?_) _ _).2
  by_cases e : j=0 <;> simp [seed,heard,e]

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,heard (inRow Penta.Fixed.source (Penta.Fixed.input q s) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (result Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ heard (inRow Penta.Fixed.source (Penta.Fixed.input q s) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Grid

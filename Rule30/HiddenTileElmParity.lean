import Rule30.HiddenTileElmSignal

/-! Each input symbol chooses the second card in a pair. A final
reversal directs the last generated contact to one of the two
indefinitely travelling fronts. -/
namespace Rule30.HiddenTile.Elm
open Oak (script key state Strike)
open Ash (period)

def parity (s : Bool) := code script (fun w => 2*w.length) (fun _ => s)
def delay (s : Bool) := code (fun w => Oak.once w.length) List.length (fun _ => s)

theorem row (w : List Bool) (s : Bool) :
    (parity s).row w=board (script w) (2*w.length) s := prepared _ _ _ _

theorem score (w : List Bool) (s : Bool) :
    state (script w) s (2*w.length+1)=(!key w s) := by
  rw [state,Oak.reversal w (by omega) (by omega),Oak.computed]

theorem raw (w : List Bool) (s : Bool) :
    occupied ((parity s).row w) (2*w.length) (2*w.length) ↔ key w s=false := by
  rw [row,(observed (script w) s (Nat.le_refl _)).2,score]
  simp

theorem response (w : List Bool) (s : Bool) :
    reports (run ((parity s).row w)) (!key w s) := by
  rw [row,←score]
  exact measured ..

theorem odd (w : List Bool) :
    (alarm (run ((parity true).row w)) ↔ w.count true%2=1) ∧
    (detector.eventually ((parity true).row w) ↔ w.count true%2=1) := by
  have p := response w true
  rw [Detector.eventually,p.1,p.2.1,Oak.odd]
  simp

theorem choice (w : List Bool) :
    Mast.flip ((parity false).row w) (center (2*w.length))=(parity true).row w :=
  by rw [row,row,literal]

theorem reverse (w : List Bool) (s : Bool) {k d j : Nat} (l : k≤2*w.length)
    (h : occupied ((parity s).row w) (2*w.length) k) (c : Strike d j) :
    let x := (parity s).row w
    let r := veto x (2*w.length) k d j
    reports r (key w s) ∧ (alarm r ↔ ¬alarm (run x)) ∧
    ((∃t,detector.fires (r t)) ↔ ¬detector.eventually x) := by
  have p := response w s
  have q : reports (veto ((parity s).row w) (2*w.length) k d j) (key w s) := by
    rw [row] at h ⊢
    have b := (observed (script w) s l).2.mp h
    have e : Oak.updated (script w) s k (2*w.length+1)=key w s := by
      have z := Oak.reversed (w:=w) (s:=s) (k:=k) b l (by omega)
      rwa [Oak.struck,Oak.replies,score,Bool.not_not] at z
    rw [←e]
    exact modified l h c
  dsimp only
  refine ⟨q,?_,?_⟩
  · rw [q.1,p.1];simp
  rw [Detector.eventually,q.2.1,p.2.1]
  simp

theorem coldStart (w : List Bool) (i : Nat) (l : i≤w.length) :
    occupied ((delay false).row w) w.length i ↔ i=w.length := by
  rw [delay,prepared,(observed _ _ l).2,Oak.state_once]
  simp;omega

theorem waits (w : List Bool) :
    detector.eventually ((delay false).row w) ∧
    alarm (run ((delay false).row w)) ∧
    ∀d j,Strike d j → reports (veto ((delay false).row w) w.length w.length d j) false := by
  have a := (coldStart w w.length (by omega)).mpr rfl
  rw [delay,prepared] at a ⊢
  have v := result (Oak.once w.length) w.length false
  refine ⟨v.1.mpr a,v.2.mpr a,?_⟩
  intro d j c
  have z := modified (Nat.le_refl w.length) a c
  rwa [Oak.cold] at z

end Rule30.HiddenTile.Elm

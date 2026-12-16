import Rule30.ForwardLoomTandemCode

/-! Read the physical rows before and through the two contacts. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Recall (Travel)
open Rejoin (Plan control fits sweep visit route)

theorem one {X Y : Row} (e : run X 1=Y) (g : X 0=true ∨ Y 0=true) :
    Travel X 1 Y := by
  refine ⟨e,?_⟩
  intro j l
  rw [show j=0 by omega]
  rintro ⟨a,b⟩
  rw [show 0+1=1 by decide,e] at b
  exact g.elim (fun v => Bool.false_ne_true (a.symm.trans v))
    (fun v => Bool.false_ne_true (b.symm.trans v))

theorem before (b c : Bool) (w : Word) :
    Travel (input b c w) 268 (visit front (first w) (stock b c)) :=
  Recall.readyAt (prepare b c) _ _

theorem near (b c : Bool) (w : Word) :
    Travel (input b c w) 404 (build (first w) (gate b c)) := by
  have j := route (incoming b c).2.1 (first w)
  rw [lengths.1] at j
  exact (before b c w).join j

theorem contact (b c : Bool) (w : Word) :
    Travel (input b c w) 405 (build (shove (initial w) true) (offer b c)) := by
  have h := Rejoin.advance _ _ _ (initial w) _ (incoming b c).2.2.1
  exact (near b c w).join (one h (Or.inr rfl))

theorem give (s : Trial) (w : Word) :
    Travel (rowA s w) 1 (receipt s w) :=
  one (Watched.Control.one _ _ _ (by simp)) (Or.inl rfl)

theorem save (s : Trial) (w : Word) : Travel (receipt s w) 48 (held s w) := by
  have g := route (parked s).2.2.1 (bridge w)
  rw [lengths.2.1] at g
  exact g

theorem deliver (s : Trial) (w : Word) : Travel (held s w) 71 (nextOffer s w) := by
  have g := route (backAgain s).1 (second w)
  rw [lengths.2.2.1] at g
  have e : fits [(true,false)] (arrive s)=true := rfl
  have h := Rejoin.advance _ _ _ (last w) _ e
  exact g.join (one h (Or.inr rfl))

theorem read (s : Trial) (w : Word) : Travel (rowA s w) 120 (nextOffer s w) :=
  ((give s w).join (save s w)).join (deliver s w)

theorem respond (s : Trial) (w : Word) : Travel (rowB s w) 1 (result s w) :=
  one (Watched.Control.one _ _ _ (by simp)) (Or.inl rfl)

theorem go (s : Trial) (w : Word) (g : s.hit=false) :
    Travel (result s w) 114 (writer s w) := by
  have k := route (complete s g).1 (tape (script w))
  rw [lengths.2.2.2] at k
  exact k

end Rule30.ForwardLoom.Tandem

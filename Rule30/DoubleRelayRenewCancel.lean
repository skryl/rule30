import Rule30.DoubleRelayRenewRelease

/-! Change the first or second already generated digit on a productive
orbit. The older data still precedes the two returning digits. The
entire queue then empties at the next round boundary. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (k : Nat) (b : Bool)

def position (b : Bool) := if b then 5 else 4
def splice (s : Supply) (k : Nat) (b : Bool) :=
  Badge.change (book s route).program (pack both) (Dial.atTurn s k (position b))

theorem held (s : Supply) (b : Bool) : position b<phases s.later := by
  unfold position phases;split <;> omega

theorem moved :
    Badge.Book.Changed (splice s k b) (book s route) (pack both) (Dial.atTurn s k (position b))
      (book (refresh s k) route) (pack (removed b)) (position b) := by
  have l : (book s route).state (pack both) (Dial.atTurn s k (position b))=pending true := by
    rw [atRound _ _ _ _ _ (held _ _),productive]
    cases b <;> rfl
  have u : (book (refresh s k) route).state (pack (removed b)) (position b)=pending false := by
    have a := atRound (refresh s k) route (removed b) 0 _ (held _ b)
    rw [Dial.atTurn,Nat.mul_zero,Nat.zero_add,spin] at a
    rw [a];cases b <;> rfl
  exact Badge.Book.selectBit (sync s route k (position b)) l u

theorem heads (q : Option Bool) (t : Nat) :
    Badge.report q (FiveRead.read (splice s k b)) t ↔
      ∃ i,t=Mealy.date i ∧
        (if i<Dial.atTurn s k (position b) then (source s route both i).tape else
          (source (refresh s k) route (removed b) (i-phases s.later*k)).tape).head?=q := by
  rw [moved s k b q t]
  apply exists_congr
  intro i
  simp only [faithful]
  by_cases l : i<Dial.atTurn s k (position b)
  · rw [if_pos l,if_pos l]
  rw [if_neg l,if_neg l,
    show position b+(i-Dial.atTurn s k (position b))=i-phases s.later*k by
      unfold Dial.atTurn at *;omega]

theorem cancel (t : Nat) :
    Badge.report none (FiveRead.read (splice s k b)) t ↔
      ∃ i,t=Mealy.date i ∧ phases s.later*(k+1)≤i := by
  rw [heads]
  apply exists_congr
  intro i
  have a := held s b
  rw [Nat.mul_succ]
  by_cases l : i<Dial.atTurn s k (position b)
  · rw [if_pos l,List.head?_eq_none_iff,emptyWord]
    unfold Dial.atTurn at l
    simp [show ¬phases s.later*k+phases s.later≤i by omega]
  rw [if_neg l,List.head?_eq_none_iff,emptyWord]
  have e : removed b≠both := by cases b <;> decide
  rw [show (refresh s k).later=s.later by rfl]
  have p := Dial.pos s
  apply and_congr_right'
  exact ⟨fun ⟨_,h⟩ => by omega,fun h => ⟨e,by omega⟩⟩

theorem first :
    let t := Mealy.date (phases s.later*(k+1))
    Badge.report none (FiveRead.read (splice s k b)) t ∧
      ∀ u,u<t → ¬Badge.report none (FiveRead.read (splice s k b)) u := by
  simp only [cancel,Mealy.date]
  exact ⟨⟨_,rfl,by omega⟩,fun u l ⟨i,g,e⟩ => by omega⟩

theorem atPhase (p : Nat) (l : position b≤p) :
    let i := Dial.atTurn s k p
    let z := (source (refresh s k) route (removed b) p).tape.head?
    Badge.report z (FiveRead.read (splice s k b)) (Mealy.date i) := by
  rw [heads]
  refine ⟨_,rfl,?_⟩
  rw [if_neg (by unfold Dial.atTurn;omega),Dial.atTurn,Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew

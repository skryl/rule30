import Rule30.CyclicScanColumnDate

/-! One diagnostic edit in the original time coordinates. The first
matches are exactly at the ordinary positive dates. This includes
seven-tick windows straddling the intervention. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def touched (v : List Bool) (t : Nat) : Row :=
  let d := contact (encode v).length
  let x := code.row v
  if t<d then run x t else run (CyclicBank.edit (run x d) 149) (t-d)

def heard (f : Nat → Row) (t : Nat) :=
  ∀ k : Fin 7, f (t+k.val) (-13)=decide (k.val=3)

theorem data (v : List Bool) :
    run (code.row v) (contact (encode v).length) 149=true ↔
      CyclicBank.Stops (CyclicBank.beginTape v) := by
  rw [encoded,verdict,decide_eq_true_eq,stops]

theorem touched.site (v : List Bool) (t : Nat)
    (l : t≤contact (encode v).length+6) :
    touched v t (-13)=run (code.row v) t (-13) := by
  unfold touched
  split
  · rfl
  next h =>
    let d := contact (encode v).length
    have a : run (code.row v) t=run (run (code.row v) d) (t-d) := by
      rw [←run_add,Nat.add_sub_of_le (by unfold d;omega)]
    conv => rhs;rw [a]
    apply light_cone
    intro j _ p
    rw [CyclicBank.edit,if_neg (by unfold d at *;omega)]

theorem touched.suffix (v : List Bool) (t : Nat) :
    let d := contact (encode v).length
    let y := CyclicBank.edit (run (code.row v) d) 149
    touched v (d+t)=run y t ∧ (heard (touched v) (d+t) ↔ Column.seen y t) := by
  dsimp only [touched,heard,Column.seen]
  refine ⟨?_,?_⟩
  · rw [if_neg (by omega),Nat.add_sub_cancel_left]
  constructor <;> intro g k
  · specialize g k
    rw [Nat.add_assoc,if_neg (by omega),Nat.add_sub_cancel_left] at g
    exact g
  rw [Nat.add_assoc,if_neg (by omega),Nat.add_sub_cancel_left]
  exact g k

theorem forced (v : List Bool) (h : ¬CyclicBank.Stops (CyclicBank.beginTape v)) :
    let f := touched v
    let d := report (encode v).length
    Balance.detector.fires (f d) ∧ (∀ t<d, ¬Balance.detector.fires (f t)) ∧
    heard f (d+42) ∧ (∀ t<d+42, ¬heard f t) := by
  obtain ⟨_,quiet,silent,q,r⟩ := oneBit v h
  have m : report (encode v).length=contact (encode v).length+1020 := by unfold report contact;omega
  dsimp only
  rw [m,show contact (encode v).length+1020+42=contact (encode v).length+1062 by omega]
  refine ⟨?_,?_,(touched.suffix v 1062).2.mpr r.1,?_⟩
  · rw [(touched.suffix v 1020).1];exact q.1
  · intro t l e
    by_cases b : t<contact (encode v).length
    · rw [touched,if_pos b] at e;exact quiet t e
    obtain ⟨k,rfl⟩ : ∃ k, t=contact (encode v).length+k :=
      ⟨t-contact (encode v).length,by omega⟩
    rw [(touched.suffix v k).1] at e
    have z := q.2 _ e;omega
  intro t l e
  by_cases b : t<contact (encode v).length
  · apply silent t
    intro k
    have z := k.isLt
    rw [←touched.site v _ (by omega)]
    exact e k
  obtain ⟨k,rfl⟩ : ∃ k, t=contact (encode v).length+k :=
    ⟨t-contact (encode v).length,by omega⟩
  exact r.2 k (by omega) ((touched.suffix v k).2.mp e)

end Rule30.CyclicScan

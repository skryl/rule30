import Rule30.HiddenTileDormant

/-!
An effective, finite Rule 30 installation and a fixed seven-cell
detector. A carrier length in unary follows the launch and hidden bits in the
input. The label is supplied initially. A cyclic tag source that sets
the label on an actual marked visit is still missing.
-/
namespace Rule30.HiddenTile.Station

def patch (n : Nat) (a b : Bool) : List Bool :=
  List.ofFn fun i : Fin (start n+26-edge n).toNat => board n a b (edge n+↑i.val)

def code : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨List.ofFn (fun i : Fin 26 => (tile false).testBit i.val),by simp⟩
  start := fun w => edge w.tail.tail.length
  data := fun w => patch w.tail.tail.length (w.head?.getD false) (w.tail.head?.getD false)

def detector : Detector where
  start := -6
  pattern := List.replicate 7 true
  nonempty := by decide

def input (n : Nat) (a b : Bool) := a :: b :: List.replicate n false

theorem encoded (n : Nat) (a b : Bool) : code.row (input n a b)=board n a b := by
  funext i
  rw [Encoding.row]
  simp only [code,input,List.tail_cons,List.head?_cons,Option.getD_some,List.length_replicate]
  split
  · rename_i h
    rw [board,if_neg (by unfold start lip port edge at *;omega),lower _ _ _ h]
    have a : ∀ j, (⟨[true,false],by decide⟩ : Period).read j=decide (j%2=0) := by
      intro j
      simp only [Period.read,List.get_eq_getElem]
      by_cases e : j%2=0
      · simp [e]
      simp [show j%2=1 by omega]
    rw [a]
    unfold edge at *
    by_cases e : i%2=1
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,List.length_replicate]
    rw [show edge n+↑(i-edge n).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  have g : start n+26≤i := by omega
  rw [top _ _ _ _ g]
  simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,patch,List.length_ofFn]
  congr 1
  have l : edge n≤start n := by unfold start lip port edge;omega
  omega

theorem fires (x : Row) (t : Nat) : detector.fires (run x t) ↔ Alarm x t := by
  simp only [Detector.fires,detector,List.length_replicate,List.get_eq_getElem,
    List.getElem_replicate]
  constructor
  · intro h i l r
    have a := h ⟨(i+6).toNat,by simp;omega⟩
    dsimp only at a
    rw [show -6+↑(i+6).toNat=i by omega] at a
    exact a
  intro h i
  have u : i.val<7 := i.isLt
  exact h _ (by omega) (by omega)

theorem verdict (n : Nat) (a b : Bool) (t : Nat) :
    detector.fires (run (code.row (input n a b)) t) ↔
      t=68*(n+1)+32 ∧ a=true ∧ b=true := by
  rw [encoded,fires]
  exact both n a b t

theorem eventually (n : Nat) (a b : Bool) :
    detector.eventually (code.row (input n a b)) ↔ a=true ∧ b=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((verdict n a b t).mp h).2
  · intro h
    exact ⟨_,(verdict n a b _).mpr ⟨rfl,h⟩⟩

theorem arbitrary (bound : Nat) :
    ∃ n, (∀ t≤bound, ¬detector.fires (run (code.row (input n true true)) t)) ∧
      detector.eventually (code.row (input n true true)) ∧
      ¬detector.eventually (code.row (input n true false)) ∧
      ¬detector.eventually (code.row (input n false true)) := by
  refine ⟨bound,?_,(eventually _ _ _).mpr ⟨rfl,rfl⟩,fun h =>
    Bool.false_ne_true ((eventually _ _ _).mp h).2,
    fun h => Bool.false_ne_true ((eventually _ _ _).mp h).1⟩
  intro t ht h
  have a := ((verdict _ _ _ _).mp h).1
  omega

end Rule30.HiddenTile.Station

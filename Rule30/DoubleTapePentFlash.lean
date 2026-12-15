import Rule30.DoubleTapePentFlashShort

/-!
One ordinary contiguous stationary word for each of the five
possible outputs. For any fixed cost through forty commands the
same length of periodic stock is enough.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler Routing.Op Watch Two.Feedback
open Quad (shield)
set_option Elab.async false

def drift (k : Nat) := 404+6*k
def elapsed (k : Nat) := 988+13*k
def period (k : Nat) := 5836+73*k
def date (k i : Nat) := (5836+73*k)*i+(988+13*k)

def pattern (q : State) (j : Int) :=
  if j< -61 then stock 0 j
  else if j< -54 then (110:Nat).testBit (j+61).toNat
  else (expanded q).testBit (j+54).toNat

def Seen (k : Nat) (x : Row) (q : State) :=
  ∀ j : Int, -4440≤j → j< -54+(length q:Int) → x (j-drift k)=pattern q j

def alarm (k : Nat) (q : State) : Detector :=
  ⟨-4440-(drift k:Int),List.ofFn (fun i : Fin (4386+length q) => pattern q (-4440+i.val)),
    by simp⟩

variable {x y : Row} {q r : State} {k t : Nat}

theorem fires : (alarm k q).fires x ↔ Seen k x q := by
  constructor
  · intro h j lo hi
    have a := h ⟨(j+4440).toNat,by simp only [alarm,List.length_ofFn];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn] at a
    rwa [show (-4440:Int)-drift k+↑(j+4440).toNat=j-drift k by omega,
      show (-4440:Int)+↑(j+4440).toNat=j by omega] at a
  intro h i
  have lt := i.isLt
  simp only [alarm,List.length_ofFn] at lt
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  rw [show (-4440:Int)-drift k+↑i.val= -4440+↑i.val-drift k by omega]
  exact h _ (by omega) (by omega)

theorem Seen.unique (a : Seen k x q) (b : Seen k x r) : q=r := by
  have w (s : State) : 20≤length s := by decide +revert +kernel
  have key : ∀ u v : State,(∀ i : Fin 20,
      (expanded u).testBit i.val=(expanded v).testBit i.val) → u=v := by decide +kernel
  apply key
  intro i
  have e := (a (-54+i.val) (by omega) (by have := w q;omega)).symm.trans
    (b _ (by omega) (by have := w r;omega))
  simpa only [pattern,if_neg (show ¬(-54:Int)+i.val< -61 by omega),
    if_neg (show ¬(-54:Int)+i.val< -54 by omega),
    show ((-54:Int)+i.val+54).toNat=i.val by omega] using e

theorem Seen.read (a : Seen k x q) : (alarm k r).fires x ↔ q=r := by
  rw [fires]
  exact ⟨a.unique,fun e => e ▸ a⟩

private theorem left (k : Nat) (y : Row) (j : Int) (lo : -4440≤j) (hi : j< -54) :
    fill (drift k) y (j+54)=pattern q j := by
  rw [fill,pattern]
  by_cases f : j< -61
  · rw [if_pos (by omega),if_pos f,show j+54-52=j+2 by omega,
      Quad.base.raw _ _ _ (by unfold Quad.cells drift;omega) (by unfold Quad.cells Quad.time drift;omega)]
    rw [Int.add_sub_cancel]
  rw [if_neg (by omega),if_neg f,if_pos hi,show j+54+7=j+61 by omega]

theorem pattern_impact (h : Impact (drift k) x y q) :
    ∀ j : Int,-4440≤j → j< -54+(length q:Int) → x j=pattern q j := by
  intro j lo hi
  by_cases e : j< -54
  · exact (h.1 _ e).trans (left _ _ _ lo e)
  have g := h.2 (j+54).toNat (by omega)
  rw [pattern,if_neg (by omega),if_neg e]
  rwa [show (-54:Int)+↑(j+54).toNat=j by omega] at g

theorem seen (h : Impact (drift k) (Five.Guarded.after x t (t+drift k)) y q) :
    Seen k (run x t) q := by
  intro j lo hi
  rw [←pattern_impact h j lo hi,Five.Guarded.after,shift,frame]
  congr 1
  omega

private def full (k : Nat) (x : Row) : Row := fun j =>
  if j< -4440 then fill (drift k) (fun _ => false) (j+54) else x (j-drift k)

theorem Seen.view (h : Seen k x q) :
    ∃ z, Strong z q ∧ ∀ j≥(-4440:Int),x (j-drift k)=z j := by
  have a : Impact (drift k) (full k x) (fun _ => false) q := by
    constructor
    · intro j hi
      rw [full]
      split
      · rfl
      rw [h _ (by omega) (by omega),left _ _ _ (by omega) hi (q:=q)]
    intro i hi
    rw [full,if_neg (by omega),h _ (by omega) (by omega),pattern,if_neg (by omega),
      if_neg (by omega),show ((-54:Int)+i+54).toNat=i by omega]
  have m : Fits (shield (drift k) (full k x)) (-61) 7 110 := by
    intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells drift;omega),a.1 _ (by omega),
      fill,if_neg (by omega),show (-61+↑i+54+7:Int).toNat=i by omega]
  refine ⟨_,⟨⟨a.low,m 4 (by decide),a.lane⟩,m,?_⟩,?_⟩
  · intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells drift;omega),a.2 i hi]
  intro j hi
  rw [Quad.shield,if_neg (by unfold Quad.cells drift;omega),full,if_neg (by omega)]

theorem Seen.not_stock (h : Seen k x q) (a : Int) :
    ¬∀ i : Fin 7,x (-61+i.val-drift k)=bit (a+i.val) := by
  have no : ∀ u : Fin 101,¬∀ i : Fin 7,(110:Nat).testBit i.val=bit (u.val+i.val) := by
    decide +kernel
  obtain ⟨_,v,e⟩ := h.view
  intro p
  apply no ⟨(a%101).toNat,by omega⟩
  intro i
  rw [←v.seam _ i.2,←e _ (by omega),p]
  apply bit.same
  dsimp only
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash

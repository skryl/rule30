import Rule30.DoubleTapeQuadLensRay

/-!
The four labels can be detected inside unmodified 80-turn loops.
The detector is a piece of periodic stock followed by the
particular expanded signal, all at fixed physical sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Ruler Routing.Op Watch Lens Two.Feedback
set_option Elab.async false

def pattern (q : State) (j : Int) :=
  if j< -71 then stock 0 j else (expanded q).testBit (j+71).toNat

def Seen (x : Row) (q : State) :=
  ∀ j : Int, -4660≤j → j< -71+(length q:Int) → x (j-675)=pattern q j

def alarm (q : State) : Detector :=
  ⟨-5335,List.ofFn (fun i : Fin (4589+length q) => pattern q (-4660+i.val)),by simp⟩

variable {x y : Row} {q r : State} {t : Nat}

theorem fires : (alarm q).fires x ↔ Seen x q := by
  constructor
  · intro h j lo hi
    have a := h ⟨(j+4660).toNat,by simp only [alarm,List.length_ofFn];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn] at a
    rwa [show (-5335:Int)+↑(j+4660).toNat=j-675 by omega,
      show (-4660:Int)+↑(j+4660).toNat=j by omega] at a
  intro h i
  have lt := i.isLt
  simp only [alarm,List.length_ofFn] at lt
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  rw [show (-5335:Int)+↑i.val= -4660+↑i.val-675 by omega]
  exact h _ (by omega) (by omega)

theorem Seen.unique (a : Seen x q) (b : Seen x r) : q=r := by
  have w (s : State) : 19≤length s := by decide +revert +kernel
  have key : ∀ u v : State,(∀ i : Fin 19,
      (expanded u).testBit i.val=(expanded v).testBit i.val) → u=v := by decide +kernel
  apply key
  intro i
  have e := (a (-71+i.val) (by omega) (by have := w q;omega)).symm.trans
    (b _ (by omega) (by have := w r;omega))
  simpa only [pattern,if_neg (show ¬(-71:Int)+i.val< -71 by omega),
    show ((-71:Int)+i.val+71).toNat=i.val by omega] using e

theorem Seen.read (a : Seen x q) : (alarm r).fires x ↔ q=r := by
  rw [fires]
  exact ⟨a.unique,fun e => e ▸ a⟩

private theorem left (y : Row) (j : Int) (lo : -4660≤j) (hi : j< -71) :
    fill 675 y (j+71)=stock 0 j := by
  rw [fill,shift,show j+71+ -69=j+2 by omega,
    base.raw _ _ _ (by unfold cells;omega) (by unfold cells time;omega)]
  rw [Int.add_sub_cancel]

theorem seen (h : Impact 675 (Five.Guarded.after x t (t+675)) y q) :
    Seen (run x t) q := by
  intro j lo hi
  have e : run x t (j-675)=Five.Guarded.after x t (t+675) j := by
    rw [Five.Guarded.after,shift,frame]
    congr 1
    omega
  rw [e,pattern]
  split
  · rename_i a
    rw [h.1 _ a,left _ _ lo a]
  have f := h.2 (j+71).toNat (by omega)
  rwa [show (-71:Int)+↑(j+71).toNat=j by omega] at f

private def full (x : Row) : Row := fun j =>
  if j< -4660 then fill 675 Watch.blank (j+71) else x (j-675)

theorem Seen.view (h : Seen x q) :
    ∃ z, Burst z q ∧ Fits z (-75) 8 175 ∧ ∀ j≥(-4660:Int),x (j-675)=z j := by
  have a : Impact 675 (full x) Watch.blank q := by
    constructor
    · intro j hi
      rw [full]
      split
      · rfl
      rw [h _ (by omega) (by omega),pattern,if_pos hi,left _ _ (by omega) hi]
    intro i hi
    rw [full,if_neg (by omega),h _ (by omega) (by omega),pattern,if_neg (by omega),
      show ((-71:Int)+i+71).toNat=i by omega]
  refine ⟨_,wave a (by decide),Lens.signal a (by decide),?_⟩
  intro j hi
  rw [shield,if_neg (by unfold cells;omega),full,if_neg (by omega)]

theorem Seen.not_stock (h : Seen x q) : ¬Stripe x (-750) 8 := by
  obtain ⟨_,_,a,b⟩ := h.view
  refine reject (a:=175) ?_ (by decide +kernel)
  intro i hi
  rw [show (-750:Int)+i= -75+i-675 by omega,b _ (by omega),a _ hi]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash

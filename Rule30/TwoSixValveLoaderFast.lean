import Rule30.TwoSixValveLoaderPack

/-!
Executable packed encoding and a size lower bound for arbitrary
stationary input columns with the same fixed eastern head.
-/
namespace Rule30.Two.Six.Valve.Loader

def fast : Encoding :=
  { encoder with
    data := fun w =>
      let p := pack w
      List.ofFn (fun j : Fin (17+w.length) => p.testBit j.val) }

theorem fast_eq : fast=encoder := by
  have e : fast.data=encoder.data := by
    funext w
    apply List.ext_getElem
    · rw [size];exact List.length_ofFn
    intro j _ _
    simp only [fast,encoder,List.getElem_ofFn,packed]
    rfl
  exact congrArg (fun f => {encoder with data := f}) e

theorem result {m : Nat} (p : Ray.Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarm (fast.row (Log.input p c)) := by
  rw [fast_eq]
  exact equivalent p c

theorem tight (n : Nat) (l : 0<n) :
    ∃ w : List Bool, w.length=n ∧
      ∀ x : Row, (∀ j≥-2, x j=Transit.Post.marker j) →
        (∀ t (h : t<w.length), run x t (-3)=w[t]) → x (-2-(n:Int))=true := by
  let y : Row := fun j => if j= -2-(n:Int) then true else Transit.Post.marker j
  let w := incoming y n
  have e : w.length=n := length ..
  refine ⟨w,e,?_⟩
  intro x f g
  have a (j : Int) (h : -2≤j) : x j=y j := by
    rw [f _ h];unfold y;rw [if_neg (by omega)]
  have t (j : Nat) (b : j<n) : run x j (-3)=run y j (-3) := by
    rw [g _ (by omega)]
    simp only [w,incoming,sampled,List.getElem_map,List.getElem_range]
  rw [determined n a t _ (by omega)]
  exact if_pos rfl

end Rule30.Two.Six.Valve.Loader

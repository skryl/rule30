import Rule30.CompassDuplexRead
import Rule30.Toffoli

/-!
The ordinary execution returns a two-tick scratch result to D.
A separate comparison changes only that intermediate bit. It changes
the four-tick output on E and persists at D on every later pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

def replaceD (x : Row) : Row := fun j => if j=5 then !x j else x j

theorem replaceD.single (x : Row) :
    replaceD x 5=(!x 5) ∧ ∀ j, j≠5 → replaceD x j=x j :=
  ⟨rfl,fun _ h => if_neg h⟩

theorem replaceD.effect (x : Row) : Rightmost (replaceD x) x 5 := by
  constructor
  · simp [replaceD]
  intro j hj
  exact (single x).2 j (by omega)

private theorem twice (x : Row) (j : Int) :
    frame x 2 j=(x j ^^ ((x (j+1)==x (j+2)) && (x (j+3)||x (j+4)))) :=
  Toffoli.twice x j

theorem replaceD.next {x : Row} (h : x 8=true) :
    frame (replaceD x) 2 4=(!frame x 2 4) ∧
    frame (replaceD x) 2 3=(frame x 2 3 ^^ (x 6 || x 7)) := by
  rw [twice,twice,twice,twice]
  change (x 4 ^^ (((!x 5)==x 6) && (x 7 || x 8)))=
      (!(x 4 ^^ ((x 5==x 6) && (x 7 || x 8)))) ∧
    (x 3 ^^ ((x 4==(!x 5)) && (x 6 || x 7)))=
      ((x 3 ^^ ((x 4==x 5) && (x 6 || x 7))) ^^ (x 6 || x 7))
  rw [h]
  exact (show ∀ f e d c b : Bool,
    (e ^^ (((!d)==c) && (b || true)))=(!(e ^^ ((d==c) && (b || true)))) ∧
    (f ^^ ((e==(!d)) && (c || b)))=((f ^^ ((e==d) && (c || b))) ^^ (c || b))
    by decide) _ _ _ _ _

private theorem armed_of_same {x y : Row} (h : Armed x) (q : Rightmost y x 5) :
    Armed y :=
  ⟨fun j hj => (q.2 j (by omega)).trans (h.east j hj),
    (q.2 8 (by decide)).trans h.enable⟩

/-- Diagnostic comparison only. No such replacement is made by
the counter, the detector, or either of the decoding procedures. -/
theorem Armed.diagnostic {x : Row} (h : Armed x) (n : Nat) :
    let t := 310*n
    let u := frame x (t+2)
    let v := frame x (t+4)
    let y := replaceD u
    let w := frame y 308
    frame y 2 4=(!v 4) ∧
    frame y 2 3=(v 3 ^^ (u 6 || u 7)) ∧
    Armed w ∧ ∀ m, Rightmost (frame w (310*m)) (frame x (t+310+310*m)) 5 := by
  let t := 310*n
  let u := frame x (t+2)
  have g := h.always n
  have e : u 8=true := by
    have a : raw u=(raw (frame x t)).scratch := by
      rw [show u=frame (frame x t) 2 from add ..,
        Port.run g.east _ (by decide),(Port.early _).1]
    exact (congrArg Port.a a).trans g.enable
  have r := replaceD.next e
  have f := front (replaceD.effect u) 308
  rw [show frame u 2=frame x (t+4) by unfold u;rw [← add]] at r
  rw [show frame u 308=frame x (t+310) by unfold u;rw [← add]] at f
  have a : Armed (frame x (t+310)) := by rw [add];exact g.returns
  refine ⟨r.1,r.2,armed_of_same a f,?_⟩
  intro m
  rw [add x (310*n+310)]
  exact front f _

end Rule30.Rotor.Front.Pair.Compass.Duplex

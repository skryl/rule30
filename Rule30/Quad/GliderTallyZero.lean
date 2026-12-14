import Rule30.Quad.GliderTallyControl

/-! At a positive count, altering only the zero-test output redirects
both addressed cells and starts the next instruction early. No marker
or clock is supplied in this intervention. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Stable Reach)

variable {x y : Row} {j k : Int} {a b : Bool} {s : Stream} {n : Nat}

set_option maxRecDepth 8000 in
private theorem highCheck (a b : Bool) (i : Fin 44) :
    agree 2 (evolve (early (.probe a b)) i.val >>> 2524) (Table.line (46+i.val))=true := by
  cases a <;> cases b <;> decide +revert +kernel

private theorem highTrace (h : Has x (j-2524) 2612 (early (.probe a b))) :
    Stable x j 46 44 := by
  intro i hi
  refine Has.replace (a:=evolve (early (.probe a b)) i >>> 2524) ?_ (Nat.le_refl _)
    (eq:=highCheck a b ⟨i,hi⟩)
  intro m hm
  rw [Nat.testBit_shiftRight,after h i (m:=2526) (by omega) (2524+m) (by omega)]
  congr 1;omega

private theorem follow (h : Has x (j-2524) 2524 (early (.probe a b))) (g : Stable x j 46 44) :
    Has (frame x 44) (j-2524) 2524 (forced (.probe a b)).raw := by
  let y : Row := fun i => if i<j-2524 then x i else (early (.probe a b)).testBit (i-(j-2524)).toNat
  have p : Has y (j-2524) 2612 (early (.probe a b)) := by
    intro i hi
    simp only [y,if_neg (show ¬j-2524+↑i<j-2524 by omega),
      show (j-2524+↑i-(j-2524)).toNat=i by omega]
  have w : Courier.Below x y j := by
    intro i hi
    by_cases e : i<j-2524
    · simp [y,e]
    simp only [y,if_neg e,h (i-(j-2524)).toNat (by omega),show j-2524+↑(i-(j-2524)).toNat=i by omega]
  have z := g.equal (highTrace p) w
  intro i hi
  rw [z _ (by omega)]
  exact after p 44 (m:=2524) (by decide) i hi

def redirect (x : Row) (j : Int) := Courier.set (frame x 2) (j-3) true

private theorem redirected (h : Pending x j (n+1) s) (p : s 0=.probe a b) :
    Has (frame (redirect x j) 44) (j-2524) 2524 (forced (.probe a b)).raw ∧
    Bank (frame (redirect x j) 44) (j-2524) 0 (rest s 1) := by
  constructor
  · apply follow
    · have f := (h.wait (t:=2) (by omega)) 0
      rw [p,show slot j 0=j-2524 by unfold slot;omega] at f
      have z := flipped f 2521
      rw [show j-2524+↑(2521:Nat)=j-3 by omega,flip,(h.zero p).1] at z
      exact z
    intro i hi m hm
    have eq : ∀ k≥j,redirect x j k=frame x 2 k := by
      intro k hk
      rw [redirect,Courier.set,if_neg (by omega)]
    rw [same eq i _ (by omega),←add,show 46+i=44+(2+i) by omega]
    exact h.quiet _ (by omega) _ hm
  have f := ((h.wait (t:=46) (by omega)).tail).align (u:=0) (by decide)
  rw [show 46=2+44 by decide,add] at f
  apply f.keep
  intro i hi
  unfold frame
  apply light_cone
  intro k _ hk
  rw [redirect,Courier.set,if_neg (by omega)]
  rfl

theorem forcedRoute (a b : Bool) : Reach (forced (.probe a b)) (finalCut a b) := by
  exact fun {_} {_} => Table.Reach.seq (forcedPath a b) (mainPath a b)
    (by cases a <;> cases b <;> decide) (by cases a <;> cases b <;> decide)

private theorem forcedExit (h : Has x k 2524 (forced (.probe a b)).raw)
    (g : Bank x k 0 s) :
    Machine (frame x (1886+23*(answer a b).toNat)) k (answer a b) s := by
  have z := forcedRoute a b h
  rw [show (finalCut a b).tick-(forced (.probe a b)).tick=1886+23*(answer a b).toNat
    by cases a <;> cases b <;> decide] at z
  refine ⟨z.2,(g.wait (by decide) ?_).align (by unfold phase;omega)⟩
  intro i hi
  rw [Table.line_eq (s:=90+i) (by omega)]
  exact z.1 i hi

theorem Pending.redirect (h : Pending x j (n+1) s) (p : s 0=.probe a b) :
    let y := Tally.redirect x j
    frame x 2 (j-3)=false ∧
    Ink (frame x 1081) (j-2524) a b false ∧ Ink (frame y 1079) (j-2524) a b true ∧
    Machine (frame x (46*(n+1)+(1932+23*(answer a b).toNat))) (j-2524) (answer a b) (rest s 1) ∧
    Machine (frame y (1930+23*(answer a b).toNat)) (j-2524) (answer a b) (rest s 1) := by
  obtain ⟨f,g⟩ := redirected h p
  refine ⟨(h.zero p).1,h.ink p,?_,?_,?_⟩
  · have z := fromMerge (a:=a) (b:=b) (forcedPath a b f).2
    change Ink (frame (frame (frame (Tally.redirect x j) 44) 66) 969) _ _ _ _ at z
    rwa [←add,←add] at z
  · have a := h.ready.step.ready
    rw [p] at a
    rw [add]
    exact a
  have z := forcedExit f g
  rwa [←add,show 44+(1886+23*(answer a b).toNat)=1930+23*(answer a b).toNat by omega] at z

end Rule30.Quad.Glider.Tally

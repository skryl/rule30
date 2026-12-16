import Rule30.ForwardLoomBobbinRingRun

/-! Embed any renewed cell in a full array. Prefixes add equal
multiples of five to the read and write positions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)

theorem locate (i : Index) (l r : Bank) (c : Pair) :
    let w := page i (l++c::r)
    w[work l+port i]?=some (answer c) ∧
    w[work l+writer i]?=some true ∧
    tally (phi i) (w.take (work l+writer i))=work l+cursor i c := by
  have e : page i (l++c::r)=body i false l ++ (cell i false c ++ page i r) := by
    simp only [page,body,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have b (j : Index) : (body j false l).length=work l := bodySize j false l
  have g : (cell i false c).length=17485 := length i false c
  obtain ⟨h1,h2,h3⟩ := facts i c
  obtain ⟨p,u,_⟩ := dates i
  dsimp only
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [List.getElem?_append_right (by rw [b];omega),b,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact h1
  · rw [List.getElem?_append_right (by rw [b];omega),b,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact h2
  rw [←b i,List.take_append,List.take_append_of_le_length (by omega),
    addTally (bodyStep i false l),b,b,h3]

theorem phases {i : Index} {t : Nat} (h : phase t=phi i) (l : Bank) (d : Nat) :
    phase (t+(work l+d))=phi i+phase d := by
  have f (a b : Nat) : phase (a+b)=phase a+phase b := Fin.ext (Nat.add_mod _ _ _)
  have e : phase (work l)=0 := by
    apply Fin.ext
    change (17485*l.length)%5=0
    rw [Nat.mul_mod]
    simp
  rw [←Nat.add_assoc,f,f,h,e,Fin.add_zero]

theorem select {x : Word} {i : Index} {t : Nat} {l r : Bank} {c : Pair}
    (h : Visible x (l++c::r) i t) :
    field x (t+(work l+port i))=some (answer c) ∧ phase (t+(work l+port i))=3 := by
  have a := (locate i l r c).1
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp a
  rw [peek h.atWord _ b,phases h.atPhase]
  exact ⟨a,(dates i).2.2.1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring

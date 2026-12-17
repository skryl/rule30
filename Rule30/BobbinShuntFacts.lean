import Rule30.BobbinShuntCheck

/-! Translate the plate checks to bits and emitted lengths on an
entire page, including every earlier counter. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank tally addTally)
open Counter (data)

theorem point {i : Index} {c : Pair} {h : Bool} {d : Nat} {v : Bool}
    (e : spot i c h d v=true) (l r : Bank) :
    let w := page i (l++c::r)
    w[work l+d]?=some v ∧
    tally (phi i) (w.take (work l+d))=work l+amount i c h d := by
  obtain ⟨y,eq⟩ := piece i c h
  have a : page i (l++c::r)=
      (body i false l++stem i c h)++(plate (idx i c h)++(y++page i r)) := by
    simp only [page,body,List.flatMap_append,List.flatMap_cons,eq,List.append_assoc]
  have b (j : Index) : (body j false l).length=work l := bodySize j false l
  have g := (bodyStep i false l).join (ready i c h)
  simp only [spot,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨le,lt⟩,v1⟩ := e
  dsimp only
  rw [a]
  let p := body i false l++stem i c h
  have k : work l+d=p.length+(d-shift i c h) := by
    rw [show p=body i false l++stem i c h from rfl,List.length_append,b,count]
    omega
  have u : d-shift i c h<(plate (idx i c h)).length := by rw [sizes];exact lt
  rw [k]
  constructor
  · rw [List.getElem?_append_right (by unfold p;omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left u]
    exact v1
  rw [List.take_append,List.take_append_of_le_length (Nat.le_of_lt u),
    addTally g,List.length_append,b,count,Nat.add_assoc]
  rfl

theorem phases {i : Index} {t : Nat} (h : phase t=phi i) (l : Bank) (d : Nat) :
    phase (t+(work l+d))=phi i+phase d := by
  have f (a b : Nat) : phase (a+b)=phase a+phase b := Fin.ext (Nat.add_mod _ _ _)
  have e : phase (work l)=0 := by
    apply Fin.ext
    change (32970*l.length)%5=0
    rw [Nat.mul_mod]
    simp
  rw [←Nat.add_assoc,f,f,h,e,Fin.add_zero]

def Reads (x : Word) (t : Nat) (l : Bank) (i : Index) (c : Pair) :=
  field x (t+(work l+low i))=some c.2 ∧ field x (t+(work l+high i))=some c.1

theorem observe {x : Word} {t : Nat} {i : Index} {l r : Bank} {c : Pair}
    (h : Visible x (l++c::r) i t) : Reads x t l i (data i c) := by
  have a := (point (checked i c).1 l r).1
  have b := (point (checked i c).2.1 l r).1
  obtain ⟨p,_⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨q,_⟩ := List.getElem?_eq_some_iff.mp b
  rw [Reads,peek h.atWord _ p,peek h.atWord _ q]
  exact ⟨a,b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt

import Rule30.Quad.GliderTableMixed

/-!
Two consecutive physical selections. The write at ray j−2748 is
both delivered and used in selecting the next pair. The replacement
theorems are separate diagnostic runs. Neither the program nor the
infinite tail requires an intervention.
-/
namespace Rule30.Quad.Glider.Table
open Ruler

variable {x : Row} {j : Int} {a b c d q : Bool} {gs : Program}

def value (x : Row) (j : Int) := pick (x (j-65)) (x (j-18)) (x (j+5))

theorem Machine.write (h : Machine x j q ((a,b)::gs)) :
    x (j+5)=q ∧ x (j-65)=a ∧ x (j-18)=b ∧ x (j-2748)=true ∧
    frame x 2114 (j-2748)=value x j ∧ value x j=pick a b q ∧
    frame x 4228 (j-5501)=frame x 2114 (j-2748) := by
  obtain ⟨l,r,start⟩ := h.cell.bits
  have done := h.handoff.1.bit
  have sent := h.step.port.bit
  rw [show j-2753+2688=j-65 by omega] at l
  rw [show j-2753+2735=j-18 by omega] at r
  rw [show j-2753+5=j-2748 by omega] at start done
  rw [show j-5506+5=j-5501 by omega] at sent
  have e : value x j=pick a b q := by rw [value,l,r,h.port.bit]
  exact ⟨h.port.bit,l,r,start,done.trans e.symm,e,sent.trans done.symm⟩

theorem Machine.twice (h : Machine x j q ((a,b)::(c,d)::gs)) :
    let z := frame x 4228
    let w := frame x 2114 (j-2748)
    w=value x j ∧ z (j-5501)=w ∧ z (j-5571)=c ∧ z (j-5524)=d ∧
    frame x 6342 (j-8254)=pick (z (j-5571)) (z (j-5524)) w ∧
    Machine (frame x 8456) (j-11012) (pick c d w) gs := by
  obtain ⟨_,_,_,_,w,e,u⟩ := h.write
  obtain ⟨_,l,r,_,a,b,_⟩ := h.step.write
  rw [show j-5506-65=j-5571 by omega] at l
  rw [show j-5506-18=j-5524 by omega] at r
  rw [show j-5506-2748=j-8254 by omega,←add] at a
  refine ⟨w,u,l,r,?_,?_⟩
  · rw [w,e,l,r]
    exact a.trans b
  rw [w,e,show 8456=4228+4228 by decide,add,show j-11012=j-5506-5506 by omega]
  exact h.step.step

theorem Machine.redirect (h : Machine x j q ((a,b)::(c,d)::gs)) (v : Bool) :
    let z := frame (Courier.set (frame x 2114) (j-2748) v) 2114
    z (j-5501)=v ∧ z (j-5571)=c ∧ z (j-5524)=d ∧
    frame z 2114 (j-8254)=pick c d v ∧
    Machine (frame z 4228) (j-11012) (pick c d v) gs := by
  obtain ⟨f,l,r,_,a,b,_⟩ := (h.replace v).write
  rw [show j-5506+5=j-5501 by omega] at f
  rw [show j-5506-65=j-5571 by omega] at l
  rw [show j-5506-18=j-5524 by omega] at r
  rw [show j-5506-2748=j-8254 by omega] at a
  exact ⟨f,l,r,a.trans b,by rw [show j-11012=j-5506-5506 by omega];exact (h.replace v).step⟩

theorem Loop.recurring (h : Loop x j q) (n : Nat) :
    let z := frame x (4228*n)
    let k := j-5506*↑n
    let w := frame z 2114 (k-2748)
    let y := frame z 4228
    z (k+5)=(q ^^ decide (n%2=1)) ∧ z (k-65)=true ∧ z (k-18)=false ∧
    z (k-2748)=true ∧ w=value z k ∧ y (k-5501)=w ∧
    y (k-5571)=true ∧ y (k-5524)=false ∧
    frame z 6342 (k-8254)=pick (y (k-5571)) (y (k-5524)) w ∧
    frame z 6342 (k-8254)=(!w) := by
  let k := j-5506*↑n
  have g := h.forever n
  obtain ⟨f,l,r,a,b⟩ := g.ready.write
  have c := g.ready.exec.port.bit
  rw [show j-5506*↑n-2753+5=k-2748 by unfold k;omega] at c
  obtain ⟨e,s,t,_,u⟩ := g.ready.returned.ready.write
  rw [show j-5506*↑n-5506+5=k-5501 by unfold k;omega] at e u
  rw [show j-5506*↑n-5506-65=k-5571 by unfold k;omega] at s u
  rw [show j-5506*↑n-5506-18=k-5524 by unfold k;omega] at t u
  rw [show j-5506*↑n-5506-2748=k-8254 by unfold k;omega,←add] at u
  rw [e,←c] at u
  refine ⟨f,l,r,a,b,e.trans c.symm,s,t,u,?_⟩
  rw [s,t] at u
  exact u.trans ((show ∀ w : Bool,pick true false w=(!w) by decide) _)

theorem Loop.probe (h : Loop x j q) (n : Nat) (a b v : Bool) :
    let z := frame x (4228*n)
    let k := j-5506*↑n
    let y := frame (Courier.set (frame z 2114) (k-2748) v) 2114
    let u := put y (k-8259) a b
    y (k-5501)=v ∧ u (k-5571)=a ∧ u (k-5524)=b ∧
    frame u 2114 (k-8254)=pick a b v ∧ Loop (frame u 4228) (k-11012) (pick a b v) := by
  let k := j-5506*↑n
  have g := (h.forever n).ready.exec.change v
  rw [show j-5506*↑n-2753+5=k-2748 by unfold k;omega,
    show j-5506*↑n-2753-2753=k-5506 by unfold k;omega] at g
  have e := g.port.bit
  rw [show k-5506+5=k-5501 by omega] at e
  have r := g.ready.load a b
  rw [show k-5506-2753=k-8259 by omega] at r
  obtain ⟨f,l,t,_,u⟩ := r.write
  rw [f,l,t,show k-5506-2748=k-8254 by omega] at u
  rw [show k-5506-65=k-5571 by omega] at l
  rw [show k-5506-18=k-5524 by omega] at t
  exact ⟨e,l,t,u,by rw [show k-11012=k-5506-5506 by omega];exact r.returned⟩

end Rule30.Quad.Glider.Table

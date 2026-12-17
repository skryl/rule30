import Rule30.BobbinTritGate

/-! The input and output positions are all phase-two writes or
skips. Changing just the selected input sites gives all four truth
table rows on the same background, after arbitrarily many sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

variable {x : Word} {j r : Nat} {a b z t : Bool} {w : Tape}

theorem readAt {v : Word} {i : Nat} (u : phase j=4) (p : line source x j=v)
    (g : v[5*i+3]?=some z) : Write x (j+(5*i+3)) 2 z := by
  have q : j%5=4 := congrArg Fin.val u
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g
  refine write ?_ ((Fifo.Gear.peek p _ l).trans g)
  apply Fin.ext
  change (j+(5*i+3))%5=2
  omega

theorem computes (u : phase j=4) (p : line source x j=input r a b z t w) :
    Write x (j+first r) 2 z ∧ Write x (j+second r) 2 t ∧
    Write x (j+(input r a b z t w).length+third r) 2 (nor z t) := by
  have q := heads r a b z t w
  have g := advance u p (gate _ _ _ _ _ _)
  exact ⟨readAt u p q.1,readAt u p q.2,readAt g.1 g.2 (result _ _ _ _ _ _)⟩

theorem order (r : Nat) (a b : Bool) (w : Tape) :
    first r<second r ∧ second r<(layer (wire a b w) (3*r)).length ∧
      third r<(layer (wire a b w) (3*r+1)).length := by
  have p := (List.getElem?_eq_some_iff.mp (heads r a b a b w).2).choose
  have v := (List.getElem?_eq_some_iff.mp (result r a b a b w)).choose
  have h := (transfer (wire a b w) (3*r)).2
  rw [atEntry] at h
  have q := (gate r a b a b w).2
  rw [q] at h
  rw [←h,atEntry]
  exact ⟨by unfold first second;omega,p,v⟩

theorem intervention (u : phase j=4) (p : line source x j=layer (wire a b w) (3*r))
    (z t : Bool) :
    let v := line source x j
    let edited := (v.set (first r) z).set (second r) t
    (∃y,line source y j=edited) ∧
    ∀y,line source y j=edited →
      Write y (j+first r) 2 z ∧ Write y (j+second r) 2 t ∧
      Write y (j+v.length+third r) 2 (nor z t) := by
  dsimp only
  rw [p,change]
  refine ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,?_⟩
  intro y q
  have f := computes u q
  have h := congrArg List.length (change r a b z t w)
  rw [List.length_set,List.length_set] at h
  rw [h]
  exact f

variable (c : Port) (x y : Word)

theorem repeated (e : c.accept x=false) (g : c.code x y=raw (wire a b w)) (r : Nat) :
    let v := wire a b w
    let j := sweep c x y v (3*r)
    let k := sweep c x y v (3*r+1)
    3*r<Weft.time c.task x y j ∧ 3*r<(layer v (3*r)).length ∧
    Seen c x y (j+first r) 2 a ∧ Seen c x y (j+second r) 2 b ∧
    Seen c x y (k+third r) 2 (nor a b) := by
  have h := turn (initial c x y e g) (3*r)
  have s := grows c x y e g (List.cons_ne_nil _ _) (3*r)
  have p := computes h.1 (h.2.trans (atEntry r a b w))
  have t := p.2.2
  rw [←atEntry] at t
  exact ⟨s.1,s.2.1,observes _ _ _ e p.1,observes _ _ _ e p.2.1,observes _ _ _ e t⟩

theorem changeable (e : c.accept x=false) (g : c.code x y=raw (wire a b w)) (r : Nat)
    (z t : Bool) :
    let v := wire a b w
    let j := sweep c x y v (3*r)
    let k := sweep c x y v (3*r+1)
    let q := line source (Weft.seed c.task x y) j
    let edited := (q.set (first r) z).set (second r) t
    (∃u,line source u j=edited) ∧
    ∀u,line source u j=edited →
      Write u (j+first r) 2 z ∧ Write u (j+second r) 2 t ∧
      Write u (k+third r) 2 (nor z t) := by
  have h := turn (initial c x y e g) (3*r)
  have p := intervention h.1 h.2 z t
  dsimp only [sweep] at p ⊢
  rw [h.2] at p ⊢
  exact p

end Rule30.ForwardLoom.Bobbin.Trit.Gate

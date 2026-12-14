import Rule30.TransitRouterStack

/-!
The output of one gate supplies the physical pulse that visits the
input of the next. Every pulse, or every second pulse, reaches it.
At the next stage the crossed bit controls whether the new pulse
is emitted, using the independently stored program bit.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open HeadContact (Train Reaches probe write)

variable (s : Base) (a b : Bool)

def Link (x : Row) :=
  let g := s.child a
  let z := frame x 1
  let d := g.e.distance g.i
  let w := write z s.q d
  let y := frame z g.wait
  s.Cell a x ∧ x s.j= !a ∧ z s.q=true ∧
    Reaches z s.q d ∧ w= !probe z s.q d ∧
    g.Cell b y ∧ y g.j=(w ^^ g.polarity) ∧
    frame y 1 g.q=(b ^^ (w ^^ g.polarity))

theorem linked {x : Row} {t : Nat}
    (h : s.Live a x ((s.child a).stage b+1+t))
    (v : (s.child a).Live b x t)
    (on : (s.child a).p ∣ (s.child a).stage b+1+t+1) : s.Link a b x := by
  let g := s.child a
  have e : g.e.period ∣ g.stage b+1+t+1 :=
    Nat.dvd_trans (Nat.dvd_mul_right _ (2^g.i)) on
  have w := h.activation e
  have r : s.p ∣ (s.child a).stage b+1+t+1 :=
    Nat.dvd_trans (Nat.dvd_mul_left _ _) e
  have c : g.p ∣ g.stage b+1+(t+1) := by
    rw [← Nat.add_assoc];exact on
  have z := (v.time 1).wire c
  have f := ((v.time 1).time g.wait).cell (g.aligned_after c)
  have law : frame (frame (frame x 1) g.wait) 1 g.q=
      (b ^^ (write (frame x 1) g.e.site (g.e.distance g.i) ^^ g.polarity)) := by
    rw [← add]
    exact z.2.2.2.2.2.1
  exact ⟨h.cell r,w.2.1,w.2.2.2,z.1,z.2.1,f,z.2.2.2.1,law⟩

theorem selects {x : Row} {t : Nat} (v : (s.child a).Live b x t)
    (on : (s.child a).e.period ∣ (s.child a).stage b+1+t+1) :
    let g := s.child a
    Reaches (frame x 1) s.q (g.e.distance g.i) ↔ g.p ∣ g.stage b+1+t+1 := by
  obtain ⟨m,u⟩ := on
  have h := (v.time 1).reaches (m:=m) (by rw [← Nat.add_assoc];exact u)
  dsimp only
  rw [u]
  exact h

private theorem delay {u : Nat} (v : 0<u) (m : Nat) :
    ∃ k<u, u ∣ m+k := by
  let k := (u-m%u)%u
  have h := Nat.mod_lt m v
  refine ⟨k,Nat.mod_lt _ v,?_⟩
  rw [Nat.dvd_iff_mod_eq_zero,show k=(u-m%u)%u by rfl,
    Nat.add_mod_mod,← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.mod_self]

theorem connections (head tail : List Bool) (t : Nat) :
    let g := s.descend head
    let z := g.child a
    let x := frame (s.descend (head++a::b::tail)).e.seed t
    ∃ k<z.p, ∀ n : Nat, g.Link a b (frame x (k+z.p*n)) := by
  let g := s.descend head
  let z := g.child a
  let x := frame (s.descend (head++a::b::tail)).e.seed t
  let u := (z.child b).lag tail+t
  have v : z.Live b x u := by
    unfold x
    rw [append,descend]
    exact z.stage_live [] b tail t
  have h : g.Live a x (z.stage b+1+u) := by
    have q := s.stage_live head a (b::tail) t
    dsimp only at q
    rw [lag,Nat.add_assoc (_+1)] at q
    exact q
  obtain ⟨k,w,c⟩ := delay z.positive (z.stage b+1+u+1)
  refine ⟨k,w,fun n => ?_⟩
  have h' := h.time (k+z.p*n)
  rw [Nat.add_assoc (z.stage b+1)] at h'
  apply g.linked a b h' (v.time _)
  change z.p ∣ z.stage b+1+(u+(k+z.p*n))+1
  rw [show z.stage b+1+(u+(k+z.p*n))+1=(z.stage b+1+u+1+k)+z.p*n by omega]
  exact Nat.dvd_add c (Nat.dvd_mul_right _ _)

end Rule30.Transit.Router.Base

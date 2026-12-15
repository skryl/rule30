import Rule30.WatchHeadCanalEast

/-! Literal visits and a response at bounded lag are both impossible
at arbitrarily late nonempty commands on one fixed installation.
This also covers every tick through a proposed deadline and
all sites in a fixed receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
open Fast (Clock)
open Compass.Pulse (Word)

def scope (c : Clock) (b : Int) (l : Nat) (r : Int) (d : Nat) :=
  (r+↑l+↑(c.P*c.E:Nat)+↑d-b).toNat

def Far (x y : Row) (a : Int) := ∀ i<a, x i=y i

def Responds (x : Row) (a r : Int) (d : Nat) :=
  ∃ y, Far x y a ∧ ∃ t≤d, ∃ i≤r, run x t i≠run y t i

variable {x y : Row} {a b r : Int} {l d j t u : Nat} {c : Clock} {v : Word}

theorem Far.unseen (g : Far x y a) (h : r+↑d<a) (p : t≤d) :
    ∀ i≤r, run x t i=run y t i :=
  fun _ _ => light_cone (fun i _ _ => g i (by omega))

theorem Far.same (g : Far x y a) (f : Detector)
    (h : f.start+↑f.pattern.length+↑d≤a) (p : t≤d) :
    f.fires (run x t) ↔ f.fires (run y t) := by
  have e (i : Fin f.pattern.length) : run x t (f.start+↑i.val)=run y t (f.start+↑i.val) :=
    light_cone (fun j _ _ => g j (by omega))
  exact ⟨fun k i => (e i).symm.trans (k i),fun k i => (e i).trans (k i)⟩

theorem Responds.reach (g : Responds x a r d) : a≤r+↑d := by
  obtain ⟨_,p,_,l,i,h,k⟩ := g
  exact Int.le_of_not_gt (fun v => k (p.unseen v l i h))

theorem Tail.expires (g : Tail c.x b l) (e : c.E+u=launch j v) (z : v≠[])
    (h : position c j u≤r+↑d) : c.P*2^j≤scope c b l r d := by
  have := g.live e z
  unfold scope
  omega

theorem Tail.beyond (g : Tail c.x b l) (e : c.E+u=launch j v) (z : v≠[])
    (h : scope c b l r d<c.P*2^j) : r+↑d<position c j u :=
  Int.lt_of_not_ge fun q => Nat.not_lt_of_ge (g.expires e z q) h

theorem Tail.delay (g : Tail c.x b l) (e : c.E+u=launch j v) (z : v≠[])
    (h : Responds (run c.x (c.P*u)) (position c j u) r d) :
    5*b+↑(c.P*u:Nat)≤5*(r+↑d+↑l)+4*↑(c.P*c.E:Nat) := by
  have := g.speed e z
  have := h.reach
  omega

theorem Tail.markedDelay (g : Tail c.x b l) (e : c.E+u=launch j v) (z : v.head?=some true)
    (h : Responds (run c.x (c.P*u)) (position c j u) r d) :
    7*b+3*↑(c.P*u:Nat)≤7*(r+↑d+↑l)+4*↑(c.P*c.E:Nat) := by
  have := g.one e z
  have := h.reach
  omega

theorem Tail.escape (g : Tail c.x b l) (r : Int) (d : Nat) :
    ∃ k, ∀ j≥k, ∀ u v, c.E+u=launch j v → v≠[] →
      r+↑d<position c j u ∧ ¬Responds (run c.x (c.P*u)) (position c j u) r d := by
  refine ⟨scope c b l r d,?_⟩
  intro i h u w e z
  have p := Nat.lt_two_pow_self (n:=i)
  have q := Nat.le_mul_of_pos_left (2^i) c.positive
  have a := g.beyond e z (r:=r) (d:=d) (by omega)
  exact ⟨a,fun f => Int.not_le_of_gt a f.reach⟩

theorem Tail.future (g : Tail c.x b l) (f : Detector) (d : Nat)
    (e : c.E+u=launch j v) (z : v≠[])
    (h : scope c b l (f.start+↑f.pattern.length-1) d<c.P*2^j)
    (p : Far (run c.x (c.P*u)) y (position c j u)) (q : t≤d) :
    f.fires (run c.x (c.P*u+t)) ↔ f.fires (run y t) := by
  have := g.beyond e z h
  rw [run_add]
  exact p.same _ (by omega) q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East

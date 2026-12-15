import Rule30.DoubleTapeProbeDuoExpand

/-! A low increment uses one positive visit. A post-write low
zero triggers the timed shift. The other field is preserved even
on simultaneous overflow of both allocated fields. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

def put (s : Store) (z : Memory) := Store.mk z s.k s.l
def pause (s : Store) := put s (observe s.mem (size s))
def finish (s : Store) (z : Memory) := put s (observe z (size s))
def largeX (s : Store) (z : Memory) := Store.mk (shift s z) (s.k+1) s.l
def incX (s : Store) :=
  let z := motion s true 1
  if test z s.k then largeX s z else finish s z
def decX (s : Store) :=
  if isXZero s then pause s else finish s (motion s false 1)

variable {s : Store} {x y : Nat} {z : Memory}

theorem finish.ready (h : Valid z) (l : x<base s) (u : y<height s)
    (e : value z (size s)=x+base s*y) :
    Holds (finish s z) x y :=
  ⟨(observe.ready h _).1,l,u,(observe.ready h _).2.2.trans e⟩

theorem Holds.pause (h : Holds s x y) : Holds (Duo.pause s) x y :=
  finish.ready h.valid h.small h.short h.total

theorem Holds.incLow (h : Holds s x y) (l : x+1<base s) :
    incX s=finish s (motion s true 1) ∧ Holds (incX s) (x+1) y := by
  have d : 1≤capacity s := by have := base.min s;have := base.le s;omega
  obtain ⟨g,_,e⟩ := h.increase 1 d
  have b := fits s l h.short
  rw [if_pos (by omega)] at e
  have r : value (motion s true 1) (size s)=x+1+base s*y := e.trans (by omega)
  have u : test (motion s true 1) s.k≠true := by
    rw [Ne,g.zero,←truncate g s.k s.l,←show size s=s.k+s.l from rfl,r,
      ←show base s=radix s.k from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
    exact Nat.succ_ne_zero _
  rw [incX,if_neg u]
  exact ⟨rfl,finish.ready g l h.short r⟩

theorem Holds.incCarry (h : Holds s x y) (l : x+1=base s) :
    incX s=largeX s (motion s true 1) ∧ Holds (incX s) (x+1) y := by
  have b := base.min s
  have d : 1≤capacity s := by have := base.le s;omega
  obtain ⟨g,p,e⟩ := h.increase 1 d
  have eq : x+base s*y+1=base s*(y+1) := by rw [Nat.mul_succ];omega
  rw [eq] at e
  have r := tail.correct p h.short e
  have u : test (motion s true 1) s.k=true := by
    rw [g.zero,←truncate g s.k s.l,←show size s=s.k+s.l from rfl,e]
    split
    · exact Nat.mul_mod_right ..
    next n =>
      have a : base s*(y+1)≤capacity s := by
        rw [capacity.eq]
        exact Nat.mul_le_mul_left _ h.short
      rw [Nat.sub_eq_zero_of_le a,Nat.zero_mod]
  obtain ⟨q,v⟩ := shift.correct g p h.short r
  rw [incX,if_pos u]
  refine ⟨rfl,q,?_,h.short,?_⟩
  · change x+1<radix (s.k+1)
    rw [radix.double,←show base s=radix s.k from rfl]
    omega
  change value (shift s (motion s true 1)) (s.k+1+s.l)=x+1+radix (s.k+1)*y
  rw [show s.k+1+s.l=size s+1 by unfold size;omega,v,radix.double,
    ←show base s=radix s.k from rfl,l,Nat.mul_comm (base s) 2]

theorem Holds.plusX (h : Holds s x y) : Holds (incX s) (x+1) y := by
  have v := h.small
  by_cases l : x+1<base s
  · exact (h.incLow l).2
  exact (h.incCarry (by omega)).2

theorem Holds.minusX (h : Holds s x y) : Holds (decX s) (x-1) y := by
  rw [decX]
  split
  next e => rw [show x-1=x by have := h.xzero.mp e;omega];exact h.pause
  next e =>
    have b := h.small
    have v : x≠0 := fun l => e (h.xzero.mpr l)
    obtain ⟨g,u⟩ := h.decrease 1 (by omega)
    exact finish.ready g (by omega) h.short (u.trans (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo

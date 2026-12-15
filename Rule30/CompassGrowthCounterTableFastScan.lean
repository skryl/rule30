import Rule30.CompassGrowthCounterTableFast

/-!
At the current post-write snapshot, check only the upper rays needed
for the new contact. A mismatch selects the arbitrary-row launch.
No candidate future configuration is inspected.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame add same)
open Scale.Fresh (Ready)

variable {k : Nat} {p : Program k} {u v : Window} {c : State k}

theorem copy (h : Holds p c u) (a : Ready v.data (-↑v.width)) (e : v.width=u.width)
    (f : ∀ i≥(u.field k).ray, v.data i=u.data i) : Holds p c v := by
  obtain ⟨i,g⟩ := h
  have r : v.field k=u.field k := by rw [Window.field,e,Window.field]
  have t := g.marker.order
  refine ⟨i,⟨a,?_,?_,?_,g.negative,?_,?_,?_,?_,?_⟩⟩
  · rw [r,g.pc]
  · rw [r,g.sum]
  · rw [r,e];exact g.interior
  · rw [r,e,g.tip]
  · rw [r]
    refine ⟨t,?_,?_,?_⟩
    · rw [f _ (by omega),g.marker.first]
    · rw [f _ (by omega),g.marker.second]
    intro j b d
    rw [f _ (by omega),g.marker.gap _ b d]
  · rw [r,f _ (Int.le_refl _),g.clear]
  · rw [r];exact g.near
  rw [r];exact g.size

variable (p) (v)

def cut :=
  (header k (reference p v.width (relay p v)).bound).ray

def accepts :=
  decide (v.width%2=0 ∧ ∀ i : Fin (1-cut p v).toNat,
    v.data (-↑i.val)=origin (v.width/2) (-↑i.val))

def jump :=
  if accepts p v then date p v.width (relay p v)-v.width/2 else travel p v

def move : Window := ⟨frame v.data (jump p v),v.width+2*jump p v⟩

theorem aligned (e : v.width%2=0) (a : v.data=origin (v.width/2)) :
    accepts p v=true := by
  rw [accepts,decide_eq_true_iff]
  exact ⟨e,fun _ => by rw [a]⟩

theorem positive (h : Ready v.data (-↑v.width)) : 0<jump p v := by
  rw [jump]
  split
  · have e := after p v.width (relay p v)
    omega
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (duration p h (relay p v)).1

theorem advanced (h : Ready v.data (-↑v.width)) :
    Holds p (relay p v) (move p v) := by
  by_cases q : accepts p v=true
  · let d := relay p v
    let r := reference p v.width d
    let w := move p v
    have j : jump p v=date p v.width d-v.width/2 := by rw [jump,if_pos q]
    rw [accepts,decide_eq_true_iff] at q
    have y : v.width/2+jump p v=date p v.width d := by
      have := after p v.width d
      omega
    have s : w.bound=2*date p v.width d := by
      change v.width+2*jump p v=_
      omega
    have z : Ready w.data (-↑w.bound) := by
      have t := h.after (jump p v)
      rw [show -(v.width:Int)-2*↑(jump p v)= -↑(v.width+2*jump p v:Nat) by omega] at t
      exact t
    have e : w.width=w.bound := measured z (Nat.le_refl _)
    have l : r.width=r.bound := (measured_at p _ _).1
    have g : r.bound=2*date p v.width d := (measured_at p _ _).2
    have eq : w.width=r.width := by rw [e,s,l,g]
    have a : Ready w.data (-↑w.width) := by rw [e];exact z
    have o : cut p v=(r.field k).ray := by rw [Window.field,l];rfl
    have f : ∀ i≥cut p v, v.data i=origin (v.width/2) i := by
      intro i b
      by_cases pos : 0<i
      · rw [h.high _ pos,(fresh _).high _ pos]
      have t := q.2 ⟨(-i).toNat,by omega⟩
      dsimp only at t
      rwa [show -↑(-i).toNat=i by omega] at t
    apply copy (placed_at p v.width d) a eq
    intro i b
    rw [physical,←y,origin,add]
    exact same f _ _ (by rw [o];exact b)
  have j : jump p v=travel p v := by rw [jump,if_neg q]
  rw [move,j]
  exact placed p h _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast

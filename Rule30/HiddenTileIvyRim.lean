import Rule30.HiddenTileIvyRise
import Rule30.HiddenTileIvySparse

/-! The first ray just beyond the 101-periodic corridor is the
complement of the continuation of the periodic medium. Its two
neighbors on the right still lie in the corridor. Their values agree
in both histories, so the difference persists until the handoff. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)

variable {x y : Row} {i : Slot} {t : Nat}

theorem Corridor.beat (h : Corridor x 16999 i) (a : 179≤t) (l : t≤153169) :
    run x t (-14)=bit (17+10*↑t) := by
  obtain ⟨_,w,f,e⟩ := h
  have q := Ruler.same e t (-14-↑t) (by unfold rail;omega)
  rw [frame,frame,Int.sub_add_cancel] at q
  rw [q,f.passed a,ordinary _ _ (by omega)]

private theorem preserve (h : Corridor x 16999 i) (a : t≤date 16999)
    (e : frame x t (-153184)=stock (86+t) (-153184)) :
    frame x (date 16999) (-153184)=stock (86+date 16999) (-153184) := by
  suffices q : ∀u:Nat,u≤date 16999 → t≤u →
      frame x u (-153184)=stock (86+u) (-153184) from q _ (Nat.le_refl _) a
  intro u l v
  induction u with
  | zero => rw [show 0=t by omega];exact e
  | succ u ih =>
    by_cases c : t=u+1
    · rw [←c];exact e
    rw [Ruler.add,Rotor.tick,←Nat.add_assoc,stock.next,ih (by omega) (by omega),
      h.fence (by omega) (by unfold rail;omega) (by unfold rail;omega),
      h.fence (by omega) (by unfold rail;omega) (by unfold rail;omega)]

theorem Launched.rim (h : Launched x 16999 i y) : run x 153170 (-14)≠bit (17+10*153170) := by
  intro g
  have e : frame x 153170 (-153184)=stock (86+153170) (-153184) := by
    rw [frame,show (-153184:Int)+(153170:Nat)= -14 by decide,g]
    decide +kernel
  have z := preserve h.free (by decide) e
  have p := h.prepared 239 (by decide)
  rw [panel,if_neg (by decide),sample,Fir.view,show rail 16999-242+239= -153184 by decide,z] at p
  exact (by decide +kernel :
    stock (86+date 16999) (-153184)≠face.testBit (239:Int).toNat) p

variable {r s : Nat → Row} {b : Nat → Slot} {m : Twig.Map} {f : Twig.Feed} {n : Nat}

def edge (s : Nat → Row) (t : Nat) := s t 0≠s (t+101) 0
def Edges (s : Nat → Row) (b : Nat → Slot) :=
  ∀k u,u≤153069 → (edge s (anchor k+u) ↔ pulseAt (b k) u ∨ u=153069)

theorem Round.last (h : Round r i m y) :
    r (gate+153069) probe≠r (gate+153170) probe := by
  rw [h.exit,h.exit,h.fly.launch.free.beat (by decide) (by decide)]
  exact Ne.symm h.fly.launch.rim

theorem Round.still (h : Round r i m y) (a : 179≤t) (l : t<153069) :
    r (gate+t) probe=r (gate+(t+101)) probe := by
  rw [h.exit,h.exit,h.fly.launch.free.beat a (by omega),
    h.fly.launch.free.beat (by omega) (by omega)]
  exact bit.same (by omega)

theorem Schedule.edges (g : Schedule r f n b) (a : ∀t,r t probe=s t 0) : Edges s b := by
  intro k u l
  by_cases m : u≤152899
  · rw [or_iff_left (show u≠153069 by omega),edge,←a,←a]
    exact g.signals.jumpAt k u m
  obtain ⟨v,h,e⟩ := g k
  rw [edge,←a,←a,anchor,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,e _ (by unfold gate period;omega),
    e _ (by unfold gate period;omega)]
  by_cases z : u=153069
  · subst u;exact iff_of_true h.last (Or.inr rfl)
  exact iff_of_false (fun p => p (h.still (by omega) (by omega))) (by unfold pulseAt;omega)

end Rule30.HiddenTile.Ivy

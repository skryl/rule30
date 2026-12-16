import Rule30.CyclicScanTempoPanel
import Rule30.WatchHeadCanalMeterThirteenSource

/-! Alignment for a phase-one sender and the 13-tick receiver. The
backward bound covers the entire prefix, including all earlier operations. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

abbrev station := CyclicScan.Canal.base
def links (r s : Nat) := Vote.links r s+15
def reach (n : Nat) (a : Bool) := delay a+129*n
def lap (s n : Nat) (a : Bool) := (s+reach n a)/13

structure Room (s n : Nat) : Prop where
  bound : ∀ k≤s, k%17+4*(k/17)+4<n
  phase : n%13=(s+10)%13

theorem space (r s : Nat) : Room s (links r s) := by
  have g := Vote.room r s
  exact ⟨fun k l => by have := g.bound k l;unfold links;omega,
    by have := g.phase;unfold links;omega⟩

structure Route (y : Nat → Row) (s n : Nat) (v a : Bool) : Prop where
  room : Room s n
  prior : ∀i<s, Lower (y i) 41 (10+i)
  face : Face (y s) (station n) v a
  future : ∀i, y (s+i)=run (y s) i

variable {x : Row} {y : Nat → Row} {s n t : Nat} {v a : Bool}

theorem Room.sync (h : Room s n) (a : Bool) : s+reach n a=13*lap s n a := by
  have := h.phase
  cases a <;> simp [lap,reach,delay] <;> omega

theorem Room.advance (h : Room s n) : lap s n false=lap s n true+1 := by
  have p := h.sync true
  have q := h.sync false
  simp only [reach,delay,↓reduceIte,Bool.false_eq_true] at p q
  omega

theorem Room.back (h : Room s n)
    (q : Lower (run x (s-t)) (station n) 1) (l : t≤s) :
    Lower x 41 (10+t) := by
  have w : Lower (run x (s-t)) (station n-41*3) 4 := Coupler.downstream q 3
  have f := CyclicScan.Canal.rewind _ w
  let j := (s-t)%17+4*((s-t)/17)
  have d : j+4<n := h.bound (s-t) (by omega)
  have z := Coupler.downstream f (n-j-4)
  rw [show station n-41*3-41*↑((s-t)%17+4*((s-t)/17):Nat)-41*↑(n-j-4:Nat)=41 by
    unfold station CyclicScan.Canal.base j;omega] at z
  have := h.phase
  exact z.phase (by unfold j;omega)

theorem route (h : Room s n) (q : Face (run x s) (station n) v a) :
    Route (run x) s n v a := by
  refine ⟨h,?_,q,fun _ => run_add _ _ _⟩
  intro t l
  apply h.back _ (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)]
  exact q.lower

/-- A sender-independent contract at the two accepted receiver dates.
The release proof may use either a packet at the requested phase or a
proof that no pulse can reach any later station. -/
structure Delivery (y : Nat → Row) (s n : Nat) (v a : Bool) : Prop where
  room : Room s n
  prior : ∀i<s, Lower (y i) 41 (10+i)
  lower : Lower (y s) (station n) 1
  future : ∀i, y (s+i)=run (y s) i
  pulse : v=false →
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.trace (y s) (station n) 1 (delay a) ∧
    Pulse (run (y s) (delay a)) (station n)
  lock : v=true → Off (y s) (station n)

theorem Route.delivery (h : Route y s n v a) : Delivery y s n v a := by
  refine ⟨h.room,h.prior,h.face.lower,h.future,?_,?_⟩
  · rintro rfl;exact h.face.packet
  rintro rfl;exact h.face.block

theorem delivery (h : Room s n) (l : Lower (run x s) (station n) 1)
    (p : v=false →
      Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.trace (run x s) (station n) 1 (delay a) ∧
      Pulse (run (run x s) (delay a)) (station n))
    (z : v=true → Off (run x s) (station n)) : Delivery (run x) s n v a := by
  refine ⟨h,?_,l,fun _ => run_add _ _ _,p,z⟩
  intro t u
  apply h.back _ (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)]
  exact l

theorem Delivery.line (l : Delivery y s n v a) : Lower (y s) 0 (11+s) := by
  have g := Coupler.downstream l.lower n
  rw [show station n-41*↑n=0 by unfold station CyclicScan.Canal.base;omega] at g
  have := l.room.phase
  exact g.phase (by omega)

theorem Delivery.idle (l : Delivery y s n v a)
    (h : ∀ i<t, ¬hit (run (y s) i) 0) : ∀ i<s+t, Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0 := by
  intro i u
  by_cases k : i<s
  · have w := l.prior i k
    exact ⟨w.west.phase (by omega),w.behind⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [l.future,←Nat.add_assoc]
  exact ⟨Coupler.rhythm l.line _ (fun r _ => h r (by omega)),h _ (by omega)⟩

theorem Route.line (l : Route y s n v a) : Lower (y s) 0 (11+s) :=
  l.delivery.line

theorem Route.idle (l : Route y s n v a)
    (h : ∀ i<t, ¬hit (run (y s) i) 0) : ∀ i<s+t, Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0 :=
  l.delivery.idle h

end Rule30.CyclicScan.Tempo

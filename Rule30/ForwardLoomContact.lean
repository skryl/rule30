import Rule30.ForwardLoomValve
import Rule30.CompassQueueFlarePort

/-!
The controller and the recurring contact share the 143-cell medium.
During a miss the contact updates its actual upper word. Eleven ticks
of the countdown have been consumed when it tests again.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare

def pulse (x : Row) := x (-2)=false ∧ x (-1)=false ∧ x 0=true ∧ x 1=false

def aligned (n d : Nat) := (38-13*↑n+39*↑d:Int)%143=12

variable {x : Row} {n d k t : Nat}

theorem rail (h : Armed x (site n)) (hn : 0<n) (t : Nat)
    (g : ∀ j<t+27, ¬lit (run x j)) (i : Int) (hi : i≤13) :
    run x t i=bit (38-13*↑n+39*↑t+i) := by
  by_cases v : ∀ j≤t/11, ¬release x (site n) j
  · have b := ((h.hold v).prefix (t%11) (by omega)).1
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at b
    rw [b _ (by dsimp [site];omega)]
    apply same
    dsimp [site]
    omega
  have z : ∃ j, j≤t/11 ∧ release x (site n) j := by
    apply Classical.byContradiction
    intro no
    exact v (fun j a r => no ⟨j,a,r⟩)
  obtain ⟨j,b,r⟩ := z
  obtain ⟨p,f⟩ := earliest ⟨j,r⟩
  have bound : p≤j := Nat.le_of_not_lt (fun a => f.2 _ a r)
  have rem : t+27≤11*p+flightTime n :=
    Nat.le_of_not_lt (fun a => g _ a (h.report f).1)
  have y := ((h.start f).run (t-11*p)).1
  rw [←run_add,show 11*p+(t-11*p)=t by omega] at y
  rw [y _ (by dsimp [center,site];dsimp [flightTime] at rem;omega)]
  apply same
  dsimp [site,phase,center]
  omega

theorem late (h : Armed x (site n)) (hn : 0<n) (p : Nat)
    (sync : aligned n (p+d))
    (wait : ∀ j<p+d+27, ¬lit (run x j)) : ¬rings (join (run x p) d) := by
  apply closed
  intro s hs i hi
  rw [←run_add,rail h hn _ (fun j hj => wait _ (by omega)) _ hi,plain]
  apply same
  unfold aligned at sync
  omega

theorem miss (h : Armed x (site n)) (hn : 0<n) (sync : aligned n d)
    (pos : 11≤d) (g : ¬low x (site n) 0) :
    Armed (run x 11) (site n) ∧ aligned n (d-11) ∧
    run (join x d) 11=join (run x 11) (d-11) ∧
    (∀ i>ray (d-11), run (join x d) 11 i=run x 11 i) ∧
    ∀ s<11, ¬lit (run (join x d) s) := by
  have e : Armed (run x 11) (site n) := h.rearmed (Classical.byContradiction
    (fun a => g (h.aperture.mp a)))
  have field (s : Nat) (hs : s<11) : Clear (run x s) (d-s) := by
    intro i hi
    rw [(h.prefix s (by omega)).1 _ (by dsimp [site];omega),plain]
    apply same
    unfold aligned at sync
    dsimp [site]
    omega
  refine ⟨e,?_,countdown pos field,?_,?_⟩
  · unfold aligned at *
    omega
  · intro i hi
    exact above _ _ _ _ (by dsimp [ray] at *;omega)
  intro s hs
  rw [countdown (by omega) (fun i hi => field i (by omega))]
  exact (field s hs).dark

/-- A high sample at site zero with both preceding spatial cells low.
The last cell at site one is essential. -/
theorem rejected (g : Clear x d) (a : 14≤d) (p : d%11=2) :
    pulse (join x d) ∧ ¬lit (join x d) := by
  have eq (i : Int) (lo : -2≤i) (hi : i≤1) : join x d i=bit (77+i) := by
    rw [g.western _ (by omega),common _ _ (by dsimp [ray];omega),plain]
    apply same
    omega
  refine ⟨?_,g.dark⟩
  rw [pulse,eq (-2) (by decide) (by decide),eq (-1) (by decide) (by decide),
    eq 0 (by decide) (by decide),eq 1 (by decide) (by decide)]
  decide

end Rule30.ForwardLoom.Valve

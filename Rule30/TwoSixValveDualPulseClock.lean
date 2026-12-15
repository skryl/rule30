import Rule30.TwoSixValveDualPulseOnline

/-!
The rolling event-divider implementation also sees the same two
warm-up completions and first target match. Its auxiliary clock
is two positions earlier in the tap list, so use a slightly wider
separation when preserving all observations through acceptance.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Track (Line Port First Found)
open Arithmetic (Tape)
open Learn (Schedule Cursor Position project)

def contacts (X : History) (z : Cursor) (u : Position) (goal : Tape) (t : Nat) :=
  Learn.clock (fun k => X k (z.sites (u.width-1))) u.width u.now (t-u.now) &&
    decide (∀ j : Fin 6, X t (z.sites (u.width+j.val))=goal j.val)

def scheduled (X : History) (z : Cursor) (u : Position) (lag t : Nat) :=
  Schedule (fun k => X k (z.sites (u.width-2))) z u.width u.now lag t

variable {s : Board} {x y : Tape} {z : Line} {u : Port} {w a t k i d b r lag : Nat}
variable {goal : Tape}

theorem first_equal (g : First x a t) (e : ∀ j, a≤j → j≤t → y j=x j) :
    First y a t := by
  exact ⟨g.1,(e _ g.1 (Nat.le_refl _)).trans g.2.1,
    fun j l p => (e _ l (Nat.le_of_lt p)).trans (g.2.2 j l p)⟩

theorem schedule_equal {z : Cursor} (g : Schedule x z w a lag b)
    (e : ∀ j, j≤b → y j=x j) : Schedule y z w a lag b := by
  obtain ⟨c,l,f⟩ := g
  have p := f.1
  have q : c≤b := by omega
  refine ⟨c,first_equal l ?_,first_equal f ?_⟩
  · exact fun j u v => Learn.wait_local (fun k _ h => e k (by omega)) _ u
  exact fun j u v => Learn.wait_local (fun k _ h => e k (by omega)) _ u

theorem clock_site (h : Calibrated s) (f : Found s (u.width+6) z)
    (g : 2*d+i+2<u.width) (l : k≤t) (p : r≤2) :
    edit s (t-d) (z.sites i) k (z.sites (u.width-r))=
    actual s k (z.sites (u.width-r)) := by
  have y := gap h (show i≤u.width-r by omega)
  rw [f.taps h (by omega),f.taps h (by omega)]
  apply west
  omega

theorem phases (h : Track.Valid s u) (f : Found s (u.width+6) z)
    (g : 2*d+i+2<u.width) (l : Track.launch u z lag≤t) :
    scheduled (edit s (t-d) (z.sites i)) (project z) (Learn.strip u) lag (Track.launch u z lag) := by
  have a := Learn.position_launch h f (by decide) lag
  exact schedule_equal a (fun j q => clock_site h.1 f g (Nat.le_trans q l) (Nat.le_refl 2))

theorem aligned (h : Track.Valid s u) (f : Found s (u.width+6) z)
    (g : 2*d+i+2<u.width) (l : First (Track.check s z u 6 goal) (Track.launch u z lag) t) :
    First (contacts (edit s (t-d) (z.sites i)) (project z) (Learn.strip u) goal)
      (Track.launch u z lag) t := by
  have p := (Learn.position_first h f (by decide)).mpr l
  apply first_equal p
  intro k a b
  have y : u.now≤k := by unfold Track.launch at a;omega
  have e : Learn.clock (fun j => edit s (t-d) (z.sites i) j (z.sites (u.width-1)))
      u.width u.now (k-u.now)=Learn.clock (Pipe.live s (z.sites (u.width-1))) u.width
      u.now (k-u.now) :=
    Learn.clock_local (fun j _ q => clock_site h.1 f g (by omega) (by decide)) _
  simp only [contacts,project,Learn.strip,Learn.contacts,e,targets h.1 f
    (show 2*d+i<u.width by omega) b]
  rfl

end Rule30.Two.Six.Valve.Dual.Pulse

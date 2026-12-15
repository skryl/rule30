import Rule30.ForwardLoomBendWheelRun

/-! The admission step changes the turn period. The original
five samples still detect exactly the empty turns at site zero,
including over the entire startup and every admission. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot)
open HiddenTile.Twig (Feed state)
open HiddenTile.Ivy (edge beats wave gate pulseAt)
open Intake (listen)

def anchor (k : Nat) := period*k+gate
def Started (x : Row) (u : Nat) (f : Feed) (i : Slot) :=
  Ready (run x u) f 0 i ∧ ∀ t,t+128289≤u → run x t 0=run x (t+884) 0

variable {x : Row} {f : Feed} {i : Slot} {n u t : Nat}

theorem Ready.wave (g : Ready x f n i) (k t : Nat) (l : t≤Ivy.horizon) :
    run x (anchor k+t) 0=Ivy.wave (state f n i k) t := by
  rw [anchor,Nat.add_assoc,run_add]
  have h := (g.after k).turn.home.sensed t l
  rw [Ivy.trace] at h
  exact h

theorem Ready.edgeAt (g : Ready x f n i) (k t : Nat) (l : t≤153069) :
    edge (run x) (anchor k+t) ↔ pulseAt (state f n i k) t ∨ t=153069 := by
  by_cases a : t≤152899
  · rw [or_iff_left (show t≠153069 by omega),edge,Nat.add_assoc,
      g.wave _ _ (by unfold Ivy.horizon;omega),g.wave _ _ (by unfold Ivy.horizon;omega)]
    exact Ivy.jumpAt _ _
  have h := (g.after k).turn.home.round
  rw [edge,anchor,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,
    run_add x (period*k),run_add x (period*k),←Ivy.trace,←Ivy.trace]
  by_cases b : t=153069
  · subst t;exact iff_of_true h.last (Or.inr rfl)
  exact iff_of_false (fun e => e (h.still (by omega) (by omega))) (by unfold pulseAt;omega)

theorem Ready.quiet (g : Ready x f n i) (k : Nat) (a : 164<t) (l : t<153069) :
    ¬edge (run x) (anchor k+t) := by
  rw [g.edgeAt k t (by omega)]
  unfold pulseAt
  omega

theorem Ready.locate (g : Ready x f n i) (h : beats (run x) 164 t) :
    ∃k,t=anchor k+164 ∧ state f n i k=0 := by
  obtain ⟨a,c⟩ := h
  by_cases l : t<gate
  · let v := t+(153069-164)-gate
    rw [show t+(153069-164)=anchor 0+v by unfold anchor v gate;omega] at c
    exact False.elim (g.quiet _ (by unfold v gate;omega) (by unfold v;omega) c)
  let k := (t-gate)/period
  let u := (t-gate)%period
  have p : u<period := Nat.mod_lt _ (by decide)
  have e : t=anchor k+u := by
    unfold k u anchor
    have := Nat.div_add_mod (t-gate) period
    omega
  rw [e] at a c
  by_cases b : 153069≤u
  · let v := u+(153069-164)-period
    rw [show anchor k+u+(153069-164)=anchor (k+1)+v by unfold anchor v period;omega] at c
    exact False.elim (g.quiet _ (by unfold v period;omega) (by unfold v;omega) c)
  by_cases r : u<164
  · rw [Nat.add_assoc] at c
    exact False.elim (g.quiet _ (by omega) (by omega) c)
  have w := ((g.edgeAt k u (by omega)).mp a).resolve_right (by omega)
  unfold pulseAt at w
  have z : u=164 := by omega
  rw [z] at e w
  exact ⟨k,e,by simpa using w⟩

theorem Ready.report (g : Ready x f n i) (t : Nat) :
    listen (run x) t ↔ ∃k,t=period*k+24616 ∧ state f n i k=0 := by
  have e (k : Nat) : anchor k+164=period*k+24616 := by unfold anchor gate;omega
  constructor
  · intro h
    obtain ⟨k,d,s⟩ := g.locate h.1
    exact ⟨k,d.trans (e k),s⟩
  rintro ⟨k,p,z⟩
  rw [←e] at p
  subst t
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [g.edgeAt _ _ (by decide),z]
    unfold pulseAt
    simp
  · rw [Nat.add_assoc,show 164+(153069-164)=153069 by decide,g.edgeAt _ _ (by decide)]
    exact Or.inr rfl
  rw [Nat.add_assoc,g.wave _ _ (by decide),g.wave _ _ (by decide),z]
  decide +kernel

theorem Started.before (g : Started x u f i) (l : t<u) : ¬listen (run x) t := by
  intro h
  by_cases e : t+128289≤u
  · exact h.2 (g.2 _ e)
  let v := t+152905-u-gate
  apply g.1.quiet (t:=v) 0 (by unfold v gate;omega) (by unfold v gate;omega)
  have b := h.1.2
  rw [edge] at b ⊢
  rw [←run_add,←run_add,
    show u+(anchor 0+v)=t+(153069-164) by unfold anchor v gate;omega,
    show u+(anchor 0+v+101)=t+(153069-164)+101 by unfold anchor v gate;omega]
  exact b

theorem Started.report (g : Started x u f i) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+period*k+24616 ∧ state f 0 i k=0 := by
  rcases Nat.lt_or_ge t u with l|l
  · exact iff_of_false (g.before l) (fun ⟨_,e,_⟩ => by omega)
  have h := g.1.report (t-u)
  simp only [listen,beats,edge,←run_add,←Nat.add_assoc,Nat.add_sub_of_le l] at h
  rw [listen,beats,edge,edge,h]
  apply exists_congr
  intro k
  exact and_congr_left' (by omega)

end Rule30.ForwardLoom.Bend.Wheel

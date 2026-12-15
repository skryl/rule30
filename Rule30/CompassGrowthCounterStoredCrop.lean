import Rule30.CompassGrowthCounterStoredSwitch

/-!
Read the moving origin from a raw snapshot. The rightmost occupied
site identifies the origin even in a padded finite crop. No running
coordinate or elapsed time is required to align the observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Ruler (frame)
open Scale.Fresh (Ready single)

theorem padded (v : Window) (a : Ready v.data (-↑v.width))
    {n : Nat} (l : v.width≤n) :
    let w : Window := ⟨v.data,n⟩
    report w=report v ∧ bit w=bit v ∧ alarm w=alarm v ∧ jump w=jump v := by
  let w := Window.mk v.data n
  have e : w.width=v.width := measured a l
  have g {α : Type} (f b : ∀ k, Program k → α) (h : ∀ k p, f k p=b k p) :
      dispatch w f=dispatch v b := by
    rw [dispatch,e,dispatch]
    exact congrArg (consult _) (funext fun k => funext (h k))
  refine ⟨?_,?_,?_,?_⟩
  · apply g
    intro k p
    rw [(padding (program p) v a l).2.1]
  · change w.data (port w)=v.data (port v)
    apply congrArg v.data
    apply g
    intro k p
    rw [Table.port,e,Table.port]
  · apply g
    intro k p
    exact (padding (program p) v a l).2.2.1
  apply g
  intro k p
  exact (Fast.padded (program p) v a l).2.1

namespace Clock

/-- A physical row cropped at any sufficiently large radius. -/
structure Crop where
  data : Row
  radius : Nat

def Covers (s : Crop) (x : Row) :=
  s.data=x ∧ ∀ i, i< -(s.radius:Int) ∨ (s.radius:Int)<i → s.data i=false

def Stream (s : Nat → Crop) (x : Row) := ∀ t, Covers (s t) (run x t)

/-- The observation origin may be translated independently on each tick. -/
def Motion (s : Nat → Crop) (x : Row) :=
  ∀ t, ∃ d : Nat, Covers (s t) (fun i => frame x t (i-↑d))

theorem Stream.motion {s : Nat → Crop} {x : Row} (h : Stream s x) : Motion s x := by
  intro t
  refine ⟨t,?_⟩
  simpa only [frame,Int.sub_add_cancel] using h t

def right (s : Crop) : Nat :=
  s.radius-Odometer.first (fun i => s.data (↑s.radius-↑i)) s.radius

def align (s : Crop) : Window :=
  ⟨fun j => s.data (j+↑(right s)),2*s.radius⟩

def Top (x : Row) := x 0=true ∧ ∀ i>0, x i=false

theorem Top.after {x : Row} (g : Top x) (t : Nat) : Top (frame x t) := by
  have b := Pulse.dark g.2 t
  exact ⟨b.1.trans g.1,b.2⟩

theorem one : Top Rule30.Counter.one := ⟨single.edge.1,single.high⟩

theorem upper {k : Nat} (p : Program k) (c : State k) : Top (initial p c).data :=
  one.after _

theorem aligned {x : Row} {s : Crop} {t : Nat}
    (h : Covers s (fun i => x (i-↑t))) (g : Top x) :
    right s=t ∧ (align s).data=x := by
  have b : s.data (↑t)=true := by
    rw [h.1]
    simp only [Int.sub_self,g.1]
  have l : t≤s.radius := by
    by_cases e : t≤s.radius
    · exact e
    rw [h.2 _ (Or.inr (by omega))] at b
    contradiction
  have f : Odometer.first (fun i => s.data (↑s.radius-↑i)) s.radius=s.radius-t := by
    apply Tally.found (by omega)
    · rw [show (s.radius:Int)-↑(s.radius-t:Nat)=↑t by omega];exact b
    intro j hj
    rw [h.1]
    exact g.2 _ (by omega)
  have e : right s=t := by rw [right,f];omega
  refine ⟨e,?_⟩
  rw [align,e]
  simp only [h.1,Int.add_sub_cancel]

theorem observe {x : Row} {s : Crop} {t : Nat} {v : Window}
    (m : ∃ d : Nat, Covers s (fun i => frame x t (i-↑d))) (g : Top x)
    (a : Ready v.data (-↑v.width))
    (e : v.data=frame x t) :
    report (align s)=report v ∧ bit (align s)=bit v ∧
      alarm (align s)=alarm v ∧ jump (align s)=jump v := by
  obtain ⟨q,h⟩ := m
  obtain ⟨r,d⟩ := aligned h (g.after t)
  have l : v.width≤2*s.radius := by
    by_cases y : v.width≤2*s.radius
    · exact y
    have m : q≤s.radius := by rw [←r,right];omega
    have j := a.edge.1
    have u := h.2 (-(v.width:Int)+↑q) (Or.inl (by omega))
    rw [h.1] at u
    simp only [Int.add_sub_cancel] at u
    rw [e,u] at j
    contradiction
  have z : align s=⟨v.data,2*s.radius⟩ := by
    have b := d.trans e.symm
    rw [←b];rfl
  rw [z]
  exact padded _ a l

def sample (u : Window) (t : Nat) : Crop := ⟨run u.data t,u.bound+t⟩

theorem stream {u : Window} (a : Ready u.data (-↑u.bound)) :
    Stream (sample u) u.data := by
  intro t
  refine ⟨rfl,?_⟩
  intro i h
  change run u.data t i=false
  have t0 := a.after t
  change i< -↑(u.bound+t:Nat) ∨ ↑(u.bound+t:Nat)<i at h
  rcases h with l|l
  · have f := t0.edge.2 (i-↑t) (by omega)
    rw [frame,Int.sub_add_cancel] at f
    exact f
  have f := t0.high (i-↑t) (by omega)
  rw [frame,Int.sub_add_cancel] at f
  exact f

end Clock
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored

import Rule30.ForwardLoomLensTune

/-! The physical receiver occupies only rays below the selected
tap. All higher Queue cells survive with a common translation. -/
namespace Rule30.ForwardLoom.Lens
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Focus.age Focus.location)
open Balance (Station)
open Ruler (frame)

variable (s : Station) {r : Nat} (h : s.ref.P=2^r) (m e : Nat)

def mount (h : s.ref.P=2^r) (m e : Nat) :=
  stretch (s.clock (factor m*e) h) m e

theorem header (k : Nat) :
    (mount s h m e).table k (mount s h m e).x=s.ref.table k s.ref.x :=
  (table (s.clock _ h) m e _).trans (s.table _ h _)

theorem trace (n : Nat) (i : Int) (l : s.ray≤i) :
    (mount s h m e).row n i=(stretch s.ref m 0).row (e+n) (i+s.shift) := by
  rw [mount,row,row,Nat.mul_add,Clock.add]
  exact s.trace _ _ _ l

theorem notch (k : Nat) (l : k≤s.address+1) :
    (mount s h m e).tap k=s.ref.tap k-s.shift := by
  rw [mount,tap]
  have d : s.ray≤s.ref.tap k-s.shift := by
    unfold Station.shift
    rcases Nat.lt_or_eq_of_le l with z|z
    · have := s.ref.decreasing z
      omega
    rw [z];omega
  apply Rightmost.unique ((s.clock (factor m*e) h).change k)
  have a := (Focus.age s.ref (factor m*e)).change k
  rw [Focus.location] at a
  change Rightmost (frame (s.start (factor m*e)) (s.ref.P*2^k)) (s.start (factor m*e)) _
  constructor
  · rw [s.trace _ _ _ d,s.initial _ _ d,Int.sub_add_cancel]
    exact a.1
  intro j v
  rw [s.trace _ _ _ (by omega),s.initial _ _ (by omega)]
  exact a.2 _ (by omega)

theorem light {i : Nat} {f : Glass.Rule} (l : 3*i+4≤s.address+1)
    (a : Glass.Ready f s.ref i) :
    Glass.Local f (mount s h m e) i := by
  have d := (ready s.ref m 0 a).localAt e
  apply d.transport (d:=mount s h m e) rfl
  intro n
  have g : s.ray≤Glass.slot s.ref i-s.shift-2 := by
    have b : s.ref.tap (s.address+1)≤s.ref.tap (3*i+4) := by
      rcases Nat.lt_or_eq_of_le l with v|v
      · exact Int.le_of_lt (s.ref.decreasing v)
      rw [v];omega
    have := Glass.span s.ref i
    unfold Station.shift
    omega
  have t : Glass.slot (mount s h m e) i=Glass.slot s.ref i-s.shift :=
    notch s h m e _ (by omega)
  rw [t,Rotor.Front.Pair.Compass.Queue.Flare.Focus.aged,
    show Glass.slot (Focus.age (stretch s.ref m 0) e) i=Glass.slot s.ref i from
      (Focus.location ..).trans (slot ..),Glass.read,Glass.read,
      trace s h m e _ _ (by omega),Int.sub_add_cancel]
  congr 1
  rw [trace s h m e _ _ (by split <;> omega)]
  congr 1
  split <;> omega

theorem selected : (mount s h m e).tap (s.address+1)=s.ray := by
  rw [mount,tap,s.selected]

theorem contact :
    let c := mount s h m e
    c.tap (s.address+1)+↑s.ticks=s.point ∧
    c.x=s.start (factor m*e) ∧ c.P=s.ref.P*factor m :=
  ⟨by rw [selected,Station.ray,Int.sub_add_cancel],rfl,rfl⟩

end Rule30.ForwardLoom.Lens

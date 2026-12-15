import Rule30.TwoSixValveTrackRun

/-!
Every request leaves a travel interval after the taps are known
and the previous reference has been recorded. Extend any past
unit-speed path, preserving previous samples and placing the probe
at the next tap before the first trailing-window sample.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)
open Mux.Walk (UnitSpeed)
open Arithmetic (Tape)

abbrev Path := Nat → Int

def Parked (w : Path) (x : Int) (t : Nat) := UnitSpeed w ∧ ∀ k, t≤k → w k=x

def shift (w : Path) (x : Int) (b : Nat) : Path :=
  fun k => if k≤b then w k else drive (w b) x (k-b)

def release (u : Port) (z : Line) (lag : Nat) :=
  max (u.now+lag+3) (max z.now (u.now+u.ref.length))

def Extends (w v : Path) (u : Port) (z : Line) (lag : Nat) (j : Int) :=
  (∀ k, k≤release u z lag → v k=w k) ∧
  Parked v j (launch u z lag-u.ref.length)

variable {s : Board} {z : Line} {u v : Port} {w : Path} {x y : Int}
variable {a b i j k n lag inc : Nat} {goal : Tape}

theorem parked (x : Int) : Parked (fun _ => x) x 0 :=
  ⟨fun _ => by simp;omega,fun _ _ => rfl⟩

theorem Parked.later (p : Parked w x a) (l : a≤b) : Parked w x b :=
  ⟨p.1,fun _ q => p.2 _ (Nat.le_trans l q)⟩

theorem Parked.speed (p : Parked w x a) (l : a≤b) (e : y≤x) :
    UnitSpeed (shift w y b) := by
  intro k
  have t := p.2 b l
  by_cases h : k<b
  · rw [shift,shift,if_pos (by omega),if_pos (by omega)]
    exact p.1 k
  by_cases q : b=k
  · subst k
    simp only [shift,if_pos (Nat.le_refl _),if_neg (show ¬b+1≤b by omega),t,drive]
    omega
  simp only [shift,if_neg (show ¬k≤b by omega),if_neg (show ¬k+1≤b by omega),drive]
  omega

theorem bound (h : Calibrated s) (j : Nat) : s.tap j≤14 := by
  have q := (initial h).begin
  change s.tap 0<14 at q
  by_cases t : j=0
  · rw [t];omega
  have f := h.rays.earlier (show 0<j by omega)
  omega

theorem west (h : Calibrated s) (l : i≤j) : s.tap j≤s.tap i := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [e];omega
  exact Int.le_of_lt (h.rays.earlier e)

theorem extent (h : Calibrated s) (f : Found s n z) (l : j<n) :
    z.prev≤s.tap j := by
  obtain ⟨e,d⟩ := f.sound h
  rw [e.prev (show z.width=n-1+1 by omega)]
  exact west h (by omega)

theorem travel (h : Calibrated s) (f : Found s n z) (l : j<n)
    (p : Parked w x u.now) (g : s.tap j≤x) (e : x≤14) (lag : Nat) :
    Extends w (shift w (s.tap j) (release u z lag)) u z lag (s.tap j) := by
  have d : u.now≤release u z lag := by unfold release;omega
  refine ⟨fun k y => if_pos y,p.speed d g,?_⟩
  intro k a
  have m := extent h f l
  have t := p.2 _ d
  change release u z lag+distance z+u.ref.length-u.ref.length≤k at a
  unfold distance at a
  rw [shift,if_neg (by omega),t,drive]
  omega

theorem Extends.result {w' : Path} (e : Extends w w' u z lag x)
    (l : launch u z lag≤v.now) :
    (∀ k, k≤u.now+u.ref.length → w' k=w k) ∧
    (∀ k, k≤u.now+lag+3 → w' k=w k) ∧
    (∀ k, launch u z lag-u.ref.length≤k → w' k=x) ∧ Parked w' x v.now :=
  ⟨fun _ t => e.1 _ (by unfold release;omega),fun _ t => e.1 _ (by unfold release;omega),
    e.2.2,e.2.later (by omega)⟩

/-- A reusable relocation interface. The earlier scout can never
force this probe to move before the previous observation ends. -/
theorem Move.travel (h : Calibrated s) (m : Move s u lag n goal inc v) :
    ∃ z, Found s (u.width+n) z ∧ launch u z lag≤v.now ∧
      ∀ j, j<u.width+n → ∀ w x, Parked w x u.now → s.tap j≤x → x≤14 →
        ∃ w', Extends w w' u z lag (s.tap j) ∧ Parked w' (s.tap j) v.now := by
  obtain ⟨z,f,t,g,rfl⟩ := m
  refine ⟨z,f,g.1,?_⟩
  intro j l w x p a b
  have y := Track.travel h f l p a b lag
  exact ⟨_,y,y.2.later (Nat.le_trans (Nat.sub_le ..) g.1)⟩

end Rule30.Two.Six.Valve.Track

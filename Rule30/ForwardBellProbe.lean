import Rule30.ForwardBellFlight

/-!
The indices of a position belong to the proof. The finite control
retains the strobe phase, the lag modulo 26, and the number of
east ticks of the current contact modulo 416. Only the scout and
the main pair test coincidence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open HeadPilot (q live)
open Ring.Peak (level gap doubles covers divides)
open ForwardTandem (Film)
open ForwardScout (Patrol)
open ForwardLocal (Locate)

structure Position where
  t : Nat
  h : Nat

def now (x : Position) := 32*x.t+x.h

def Traces (L : Film) (O : Nat) := ∀ t, L t=live (O+t)
def Ready (O : Nat) (x : Position) := 0<O+x.t ∧ x.h≤lag (O+x.t)

def probe (L : Film) (a b : Position) (r : Nat) :=
  ∃ h x l n, Locate a.h (eye (L a.t) a.h) h x l ∧ Patrol L a.t 0 h l h n ∧
    b=⟨a.t+n,h⟩ ∧ r=n%13

variable {s k t i r O : Nat} {L : Film} {a b c : Position}

theorem probe_unique (f : probe L a b i) (g : probe L a c r) : b=c ∧ i=r := by
  obtain ⟨_,_,_,_,p,f,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,q',g,rfl,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := p.unique q'
  obtain rfl := f.unique g
  exact ⟨rfl,rfl⟩

theorem farther (h : level s<level t) : depth s<depth t := by
  have e := q.decreasing h
  have x := (q.geometry (level s)).2.1
  have y := (q.geometry (level t)).2.1
  unfold depth
  omega

theorem fresh (f : 0<s) : depth s<depth (s+gap s) := by
  have h := doubles f
  apply farther
  by_cases l : level (s+gap s)≤level s
  · have k : gap (s+gap s)≤gap s := Nat.pow_le_pow_right (by decide) l
    have e : 0<gap s := Nat.two_pow_pos _
    omega
  omega

theorem previous (f : 0<s) (u : 0<k) (v : k<gap s) :
    depth (s+k)<depth s ∧ k+gap (s+k)≤gap s := by
  have h : level (s+k)<level s := by
    by_cases m : level s≤level (s+k)
    · have r : gap s∣s+k := (divides (by omega) _).mpr m
      have g := Nat.le_of_dvd u ((Nat.dvd_add_iff_right (covers f)).mpr r)
      omega
    omega
  have d : gap (s+k) ∣ gap s := Nat.pow_dvd_pow 2 (Nat.le_of_lt h)
  have b : gap (s+k) ∣ s+gap s := Nat.dvd_add (Nat.dvd_trans d (covers f)) d
  have j := Nat.le_of_dvd (by omega : 0<s+gap s-(s+k))
    (Nat.dvd_sub b (covers (by omega : 0<s+k)))
  exact ⟨farther h,by omega⟩

theorem attempts (f : Traces L O) (u : 0<O+t) :
    Patrol L t 0 (lag (O+t)) (side (O+t)) (lag (O+t)) (gap (O+t)) := by
  apply ForwardScout.schedule
  · exact early _
  · rw [f,←Nat.add_assoc]
    exact deeper (by omega) (fresh u)
  intro k h v
  rw [f,←Nat.add_assoc]
  obtain ⟨w,r⟩ := previous u h v
  refine ⟨_,shallow (by omega) (Nat.le_of_lt w),?_⟩
  change 32*k+lag (O+t+k)<32*gap (O+t)
  have := early (O+t+k)
  omega

theorem hop (f : Traces L O) (g : Ready O a) :
    ∃ b, probe L a b (gap (O+a.t)%13) ∧ Ready O b ∧
      b.t=a.t+gap (O+a.t) ∧ b.h=lag (O+a.t) := by
  have u := fresh g.1
  refine ⟨⟨a.t+gap (O+a.t),lag (O+a.t)⟩,
    ⟨_,eye (live (O+a.t)) (lag (O+a.t)),_,_,?_,attempts f g.1,rfl,rfl⟩,?_,rfl,rfl⟩
  · rw [f]
    exact locate g.1 g.2
  have y := g.1
  dsimp only [Ready]
  rw [←Nat.add_assoc]
  unfold lag
  omega

theorem patrol_pos {h u n : Nat} {l : Bool} (d : Patrol L t 0 h l u n) : 0<n := by
  induction d with
  | hear x _ => exact x.pos
  | retry _ _ _ ih => exact ih

theorem moves (h : probe L a b i) : a.h≤b.h ∧ a.t<b.t ∧ now a+32≤now b := by
  obtain ⟨_,_,_,n,u,d,rfl,_⟩ := h
  have m := patrol_pos d
  have := u.count
  simp only [now]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Route

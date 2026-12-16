import Rule30.TrackChimeSievePulse

/-! Exactly one loss per positive trial. Its ray is the dyadic
valuation of the launch tick interpreted as a tap number. -/
namespace Rule30.TrackChime.Sieve
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 300000

theorem valuation (n : Nat) (l : 0<n) : ∃j a : Nat,n=2^j*a ∧ a%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : n%2=1
    · exact ⟨0,n,by simp,v⟩
    obtain ⟨j,a,e,f⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨j+1,a,?_,f⟩
    rw [Nat.pow_succ',Nat.mul_assoc,←e]
    omega

variable {c : Clock} {n j a u : Nat}

theorem strict (c : Clock) {k l : Nat} (v : k<l) : c.distance k<c.distance l := by
  have z := c.decreasing v
  unfold Clock.tap at z
  omega

theorem distinct (c : Clock) {k l : Nat} (v : c.distance k=c.distance l) : k=l := by
  by_cases h : k<l
  · have := strict c h;omega
  by_cases f : l<k
  · have := strict c f;omega
  omega

theorem firstDiff (e : c.P=1) (h : n=2^j*a) (v : a%2=1) :
    (∀s,s<c.distance j → diff c.x c.d n s=false) ∧
      diff c.x c.d n (c.distance j)=true := by
  have f := Short.odd c j a v
  rw [e,Nat.one_mul,←h] at f
  have y : c.tap j+↑(c.distance j)=c.d := by unfold Clock.tap; omega
  have r : Pulse.column n (c.tap j) (c.distance j)=c.d+↑n := by
    unfold Pulse.column
    omega
  constructor
  · intro s b
    have w := Pulse.before f b
    rw [r,y] at w
    simp [diff,raw,w]
  have w := Pulse.edge f (c.distance j)
  rw [r,y] at w
  simp [diff,raw,w]

theorem present (e : c.P=1) (h : n=2^j*a) (v : a%2=1) :
    live c.x c.d n u=true ↔ u≤c.distance j := by
  obtain ⟨l,r⟩ := firstDiff e h v
  rw [untouched]
  constructor
  · intro f
    by_cases k : c.distance j<u
    · have := f _ k
      rw [r] at this
      contradiction
    omega
  exact fun b s f => l s (by omega)

theorem expired (e : c.P=1) (h : n=2^j*a) (v : a%2=1) :
    loss c.x c.d n u=true ↔ u=c.distance j := by
  obtain ⟨l,r⟩ := firstDiff e h v
  rw [loss,Bool.and_eq_true,present e h v]
  constructor
  · rintro ⟨f,d⟩
    by_cases k : u<c.distance j
    · rw [l _ k] at d
      contradiction
    omega
  rintro rfl
  exact ⟨Nat.le_refl _,r⟩

theorem prior (e : c.P=1) :
    marked c.x c.d n u=true ↔ ∃k : Nat,2^k<n ∧ u=c.distance k := by
  rw [history]
  constructor
  · rintro ⟨m,l,b⟩
    have z : m≠0 := fun h => by rw [h,noZero] at b;contradiction
    obtain ⟨k,a,f,v⟩ := valuation m (by omega)
    have := Nat.le_mul_of_pos_right (2^k) (show 0<a by omega)
    exact ⟨k,by omega,(expired e f v).mp b⟩
  rintro ⟨k,l,r⟩
  exact ⟨2^k,l,(expired e (show 2^k=2^k*1 by omega) (by decide)).mpr r⟩

end Rule30.TrackChime.Sieve

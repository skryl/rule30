import Rule30.TrackChimeSieveTap

/-! After a ray records its first expiry, every later passing flag
increments its own label on this ray. Thus all expiries report
their exact rank modulo three using finite state only. -/
namespace Rule30.TrackChime.Sieve
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 300000

def residue (j : Nat) : Fin 3 := ⟨j%3,by omega⟩

theorem successor (j : Nat) : residue j+1=residue (j+1) := by
  apply Fin.ext
  change (j%3+1)%3=(j+1)%3
  omega

theorem level (x : Row) (d : Int) (n u v : Nat) (l : u≤v)
    (h : ∀k,u≤k → k<v → marked x d n k≠true) :
    tag x d n v=tag x d n u := by
  induction v with
  | zero => rw [show u=0 by omega]
  | succ v ih =>
    by_cases z : u=v+1
    · rw [z]
    rw [tag,if_neg (h _ (by omega) (by omega)),ih (by omega) (fun k a b => h k a (by omega))]

variable {c : Clock} {n j a u : Nat}

theorem rank (e : c.P=1) (z : 2^j≤n) :
    tag c.x c.d n (c.distance j)=residue j := by
  induction j with
  | zero =>
    have f (k : Nat) (_ : 0≤k) (l : k<c.distance 0) : marked c.x c.d n k≠true := by
      intro m
      obtain ⟨i,_,v⟩ := (prior e).mp m
      by_cases b : i=0
      · rw [b] at v;omega
      have := strict c (show 0<i by omega)
      omega
    rw [level _ _ _ _ _ (Nat.zero_le _) f]
    rfl
  | succ j ih =>
    have s : 2^j<n := by
      rw [Nat.pow_succ] at z
      have := Nat.two_pow_pos j
      omega
    have a := strict c (Nat.lt_succ_self j)
    have f (k : Nat) (b : c.distance j+1≤k) (l : k<c.distance (j+1)) :
        marked c.x c.d n k≠true := by
      intro m
      obtain ⟨i,_,v⟩ := (prior e).mp m
      by_cases q : i=j
      · rw [q] at v;omega
      by_cases r : i=j+1
      · rw [r] at v;omega
      by_cases t : i<j
      · have := strict c t;omega
      have := strict c (show j+1<i by omega)
      omega
    have p : marked c.x c.d n (c.distance j)=true := (prior e).mpr ⟨j,s,rfl⟩
    rw [level _ _ _ _ _ a f,tag,if_pos p,ih (by omega),successor]

theorem label (e : c.P=1) (h : n=2^j*a) (v : a%2=1) :
    ∀u,(state c.x c.d n u).expired=true ↔
      u=c.distance j ∧ (state c.x c.d n u).label=residue j := by
  intro u
  rw [stop,expired e h v]
  have z := Nat.le_mul_of_pos_right (2^j) (show 0<a by omega)
  exact ⟨fun r => ⟨r,by rw [r];exact rank e (by omega)⟩,And.left⟩

theorem launches (e : c.P=1) :
    live c.x c.d n (c.distance j)=true ↔ 2^j ∣ n := by
  by_cases z : n=0
  · rw [z,untouched]
    simp [diff,raw]
  obtain ⟨k,m,h,v⟩ := valuation n (by omega)
  rw [present e h v]
  constructor
  · intro l
    have k0 : j≤k := by
      by_cases b : k<j
      · have := strict c b;omega
      omega
    rw [h]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ k0) (Nat.dvd_mul_right _ _)
  intro l
  by_cases b : j<k
  · exact Nat.le_of_lt (strict c b)
  by_cases r : j=k
  · rw [r];omega
  have y := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1≤j by omega)) l
  rw [Nat.pow_succ,h] at y
  obtain ⟨u,r⟩ := y
  rw [Nat.mul_assoc] at r
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) r
  omega

end Rule30.TrackChime.Sieve

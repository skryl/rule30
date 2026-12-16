import Rule30.TrackChimeDividerTrain

/-! A shift register clocked by the local active flag. Only the
chosen d slots are used and every tap has d at most 529. -/
namespace Rule30.TrackChime.Divider
open Sieve (Beat Count)
set_option Elab.async false
set_option maxHeartbeats 300000

def rack (h f : Wire) : Nat → Nat → Bool
  | 0,_ => false
  | t+1,d => if h t then (if d=0 then f t else rack h f t (d-1)) else rack h f t d

def delay (h f : Wire) (d t : Nat) := h t && if d=0 then f t else rack h f t (d-1)

theorem load (h f : Wire) (d t : Nat) :
    rack h f t d=true ↔
      ∃m,m<t ∧ delay h f d m=true ∧ ∀v,m<v → v<t → h v≠true := by
  induction t with
  | zero => simp [rack]
  | succ t ih =>
    by_cases x : h t=true
    · rw [rack,if_pos x]
      constructor
      · intro r
        exact ⟨t,by omega,by rw [delay,x,Bool.true_and];exact r,
          fun _ _ _ => by omega⟩
      rintro ⟨m,l,b,g⟩
      have e : m=t := by
        by_cases y : m<t
        · exact False.elim (g t y (by omega) x)
        omega
      rw [e,delay,x,Bool.true_and] at b
      exact b
    rw [rack,if_neg x,ih]
    constructor
    · rintro ⟨m,l,b,g⟩
      refine ⟨m,by omega,b,fun v a c => ?_⟩
      by_cases y : v=t
      · rwa [y]
      exact g _ a (by omega)
    rintro ⟨m,l,b,g⟩
    have y : m≠t := by intro w;rw [w,delay,Bool.and_eq_true] at b;exact x b.1
    exact ⟨m,by omega,b,fun v a c => g _ a (by omega)⟩

theorem hop (h f : Wire) (d t : Nat) :
    delay h f (d+1) t=true ↔ ∃m,delay h f d m=true ∧ Beat h m t := by
  simp only [delay,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Bool.and_eq_true,load]
  constructor
  · rintro ⟨b,m,l,z,g⟩
    exact ⟨m,z,l,b,g⟩
  rintro ⟨m,z,l,b,g⟩
  exact ⟨b,m,l,z,g⟩

theorem shifted (h f : Wire) (d t : Nat) (v : ∀m,f m=true → h m=true) :
    delay h f d t=true ↔ ∃m,f m=true ∧ Count h m d t := by
  induction d generalizing t with
  | zero =>
    simp only [delay,if_true,Bool.and_eq_true]
    constructor
    · exact fun z => ⟨_,z.2,.zero⟩
    rintro ⟨m,l,r⟩
    cases r
    exact ⟨v _ l,l⟩
  | succ d ih =>
    rw [hop]
    constructor
    · rintro ⟨m,z,b⟩
      obtain ⟨u,k,g⟩ := (ih m).mp z
      exact ⟨u,k,.succ g b⟩
    rintro ⟨m,z,b⟩
    cases b with
    | succ k g => exact ⟨_,(ih _).mpr ⟨m,z,k⟩,g⟩

theorem slow {h f : Wire} {s n q : Nat} (p : 0<s) (v : ∀t,h t=true ↔ s ∣ t)
    (r : Train f n q) (a : s ∣ n) (b : s ∣ q) (d : Nat) :
    Train (delay h f d) (n+d*s) q := by
  have z (m : Nat) (e : f m=true) : s ∣ m := by
    obtain ⟨k,rfl⟩ := (r.2 _).mp e
    exact Nat.dvd_add a (Nat.dvd_mul_left_of_dvd b _)
  refine ⟨r.1,fun t => ?_⟩
  rw [shifted h f d t (fun m e => (v m).mpr (z m e))]
  constructor
  · rintro ⟨m,e,c⟩
    have l := (Sieve.exactCount p v (z m e) d t).mp c
    obtain ⟨k,u⟩ := (r.2 _).mp e
    exact ⟨k,by omega⟩
  rintro ⟨k,u⟩
  have g := (r.2 _).mpr ⟨k,(rfl : n+k*q=n+k*q)⟩
  exact ⟨_,g,(Sieve.exactCount p v (z _ g) _ _).mpr (by omega)⟩

end Rule30.TrackChime.Divider

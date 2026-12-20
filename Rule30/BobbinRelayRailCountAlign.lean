import Rule30.BobbinRelayRailCountRigid

/-! The displacement of a sufficiently long unary profile fixes the
phase of a successful transfer, independent of the proposed command.
An odd horizontal displacement is impossible. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {x y : Tape} {a w l k i j p : Nat}

theorem large (h : Holds x a i) : 2≤a := by
  have q := digitAt (hasPulse h).1 2 (by decide)
  have r : phase 2=warm := rfl
  rw [r] at q
  match a with
  | 0 => contradiction
  | 1 =>
    generalize passes x 2=t at q
    rw [state,state] at q
    cases e : t 0 <;> rw [e] at q <;> contradiction
  | _+2 => omega

theorem pull (s : 2≤a) (h : Band x (a+2*w) 0 l) (r : 5*w+k≤l) :
    Band (passes x (3*w)) a 0 k := by
  induction w generalizing x l with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at h
    exact fun t u => h t (by omega)
  | succ w ih =>
    have q : Band (passes x 3) (a+2*w) 0 (l-5) := by
      rw [show a+2*(w+1)=a+2*w-2+4 by omega] at h
      rw [show a+2*w=a+2*w-2+2 by omega]
      exact peel h (by omega)
    rw [show 3*(w+1)=3+3*w by omega,passes_add]
    exact ih q (by omega)

theorem sync (h : Band x a p 4) (q : Band x a 0 4) : p%7=0 := by
  have one (i : Nat) (u : i<4) : phase (p%7+i)=phase i := by
    rw [cycle (p%7+i) (p+i) (by omega),←h i u,q i u,Nat.zero_add]
  have t : ∀ v : Fin 7,phase v.val=phase 0 → phase (v.val+1)=phase 1 →
      phase (v.val+2)=phase 2 → phase (v.val+3)=phase 3 → v.val=0 := by decide +kernel
  exact t ⟨p%7,by omega⟩ (one 0 (by omega)) (one 1 (by omega))
    (one 2 (by omega)) (one 3 (by omega))

theorem odd (h : Band x a p 4) (q : Band x (a+1) 0 4) : False := by
  have r (i : Nat) (u : i<3) :
      ((phase (p%7+(i+1))).next (phase i).bit)=phase (i+1) := by
    have z := q (i+1) (by omega)
    rw [Nat.zero_add,state,h _ (by omega),passes,scan,q i (by omega),Nat.zero_add] at z
    rw [cycle (p%7+(i+1)) (p+(i+1)) (by omega)]
    exact z
  have b : (phase (p%7)).next (x a)=phase 0 := by
    rw [cycle (p%7) p (by omega),←h.here (by omega)]
    exact q.here (by omega)
  have t : ∀ v : Fin 7,∀b : Bool,(phase v.val).next b=phase 0 →
      (phase (v.val+1)).next (phase 0).bit=phase 1 →
      (phase (v.val+2)).next (phase 1).bit=phase 2 →
      (phase (v.val+3)).next (phase 2).bit=phase 3 → False := by decide +kernel
  exact t ⟨p%7,by omega⟩ (x a) b (r 0 (by omega)) (r 1 (by omega)) (r 2 (by omega))

theorem aligned (hx : Holds x a i) (hy : Holds (passes x k) (a+w) j)
    (s : k+3*(w/2)+4≤7*(i+1)) (t : 5*(w/2)+4≤7*(j+1)) :
    w%14=(4*k)%14 := by
  have h := (band hx (Nat.le_refl _)).skip (k+3*(w/2)) 4 s
  rw [Nat.zero_add,passes_add] at h
  have v := large hx
  rcases show w=2*(w/2) ∨ w=1+2*(w/2) by omega with r|r
  · have q := band hy (Nat.le_refl _)
    rw [r] at q
    have e := sync h (pull v q t)
    omega
  have q := band hy (Nat.le_refl _)
  rw [show a+w=a+1+2*(w/2) by omega] at q
  exact False.elim (odd h (pull (by omega) q t))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force

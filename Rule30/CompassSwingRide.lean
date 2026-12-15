import Rule30.CompassSwingMotion

/-!
A single chronological traversal replaces copying intervals
or preserving an earlier row. Its only growing data are the
current ray and the signed cursor. The arrival is selected
by the first zero of that cursor after the last turn.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film Cursor Aligned Prepare Find opening terminal)
open CTS (Program)
open Queue (panel limit body)
open Pulse (Word)

/-- Times and signed positions are coordinates of the run. All
contacts are first occurrences. The last scan starts afresh at
the upper edge of the lower register on the arriving row. -/
def Ride (L : Film) (a : Cursor) (B : Nat) (lit : Bool) (b : Cursor) :=
  if B=0 then b=a ∧ lit=false else
    ∃ c u v, Prepare L a c ∧ Count L c.ray (B/16) c.time u ∧
      lit= !(L u c.ray) ∧ Beat L c.ray u v ∧
      Journey a.time c.time u v B b.time ∧ Find (L b.time) (-3) b.ray

variable {p : Program} {L : Film} {s t n j : Nat} {w : Word}
variable {a b c : Cursor} {f g : Bool}

theorem strict (p : Program) (s t : Nat) (u : s<t) :
    (panel p).stream s≠(panel p).stream t := by
  intro h
  let q := panel p
  have v : q.matchesAt (q.stream (s+(t-s))) (q.stream s) t=true := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt u),h,q.band]
    exact fun _ _ _ => rfl
  have d := Nat.le_of_dvd (by omega : 0<t-s) ((q.period ..).mp v)
  have r : t<2^t := Nat.lt_two_pow_self
  omega

theorem times (h : Aligned p L a s) (k : Aligned p L c t) (v : a.time≤c.time) :
    s+(c.time-a.time)=t := by
  have y := h.future (c.time-a.time)
  rw [Nat.add_sub_of_le v,k.now] at y
  rcases Nat.lt_trichotomy (s+(c.time-a.time)) t with z|z|z
  · exact False.elim (strict p _ _ z y.symm)
  · exact z
  exact False.elim (strict p _ _ z y)

theorem later (h : Prepare L a c) (e : a.ray< -2) : a.time<c.time := by
  induction h with
  | last u => exact (u.forward e).1
  | step u _ ih =>
    have z := u.forward e
    exact Nat.lt_trans z.1 (ih (by omega))

theorem turns (h : Aligned p L a (opening n w)) :
    ∃ c, Prepare L a c ∧ Aligned p L c (2^(limit (3*n) w+3)) ∧
      a.time≤c.time ∧ c.time≤a.time+2^(limit (3*n) w)*8 := by
  obtain ⟨c,u,z⟩ := ForwardTandem.prepare h
  have lo := later u h.high.1
  have e := times h z.rear (Nat.le_of_lt lo)
  rw [terminal,Nat.pow_add,show 2^3=8 by decide] at e
  exact ⟨c,u,z.rear,by omega,by omega⟩

theorem Ride.unique {B : Nat} (h : Ride L a B f b) (g' : Ride L a B g c) :
    f=g ∧ b=c := by
  rw [Ride] at h g'
  split at h
  · rename_i z
    rw [if_pos z] at g'
    exact ⟨h.2.trans g'.2.symm,h.1.trans g'.1.symm⟩
  rename_i z
  rw [if_neg z] at g'
  obtain ⟨u,r,l,p₁,t₁,rfl,e₁,j₁,b₁⟩ := h
  obtain ⟨u',r',l',p₂,t₂,rfl,e₂,j₂,b₂⟩ := g'
  obtain rfl := p₁.unique p₂
  obtain rfl := t₁.unique t₂
  obtain rfl := e₁.unique e₂
  rw [journey] at j₁ j₂
  have d : b.time=c.time := by omega
  cases b;cases c
  dsimp only at d
  subst d
  exact ⟨rfl,(Cursor.mk.injEq ..).mpr ⟨rfl,b₁.unique b₂⟩⟩

theorem Ride.forward {B : Nat} (h : Ride L a B f b) : a.time≤b.time := by
  rw [Ride] at h
  split at h
  · rw [h.1];exact Nat.le_refl _
  obtain ⟨_,_,_,_,_,_,_,g,_⟩ := h
  rw [journey] at g
  omega

theorem ride (h : Aligned p L a (opening n w)) (v : Word)
    (wide : body v=0 ∨ 32≤body v) :
    ∃ b, Ride L a (body v) (decide (body v/16%2=1)) b ∧
      Aligned p L b (opening n (w++v)) ∧ b.time=a.time+2^(limit (3*n) w)*body v := by
  rcases wide with z|z
  · rw [←ForwardTandem.added,z,Nat.mul_zero,Nat.add_zero]
    exact ⟨a,by simp [Ride],h,rfl⟩
  let k := limit (3*n) w
  let t := 2^k*body v
  obtain ⟨c,q,g,l,u⟩ := turns h
  have y := cycles g (body v/16)
  have r := light g (body v/16)
  have e := cycle g (body v/16)
  rw [Nat.pow_add,show 2^3=8 by decide] at y r e
  have s : 0<opening n (w++v) := Nat.add_pos_left (Queue.range ..).1 _
  obtain ⟨j,jh⟩ := ForwardTandem.present p _ s
  have fut : ∀ m, L (a.time+t+m)=(panel p).stream (opening n (w++v)+m) := by
    intro m
    rw [Nat.add_assoc,h.future,←Nat.add_assoc]
    exact congrArg (fun i => (panel p).stream (i+m)) (ForwardTandem.added n w v)
  rw [←show L (a.time+t)=(panel p).stream (opening n (w++v)) from fut 0] at jh
  refine ⟨⟨a.time+t,j⟩,?_,⟨s,fut,jh⟩,rfl⟩
  rw [Ride,if_neg (by omega)]
  refine ⟨c,_,_,q,y,?_,e,(reflected _ _ _ _ _ l u z).mpr rfl,
    jh.find (by have := jh.1;omega) (by decide)⟩
  rw [r,Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end Rule30.Rotor.Front.Pair.Compass.Swing

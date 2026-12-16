import Rule30.TrackQuorumTripleCalendar

/-! Place three copies of a data bit. Their residues implement
arm, clear and test without supplemental marker bits. -/
namespace Rule30.TrackQuorum.Triple
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

def put (p : CTS.Program) (t b r : Nat) :=
  base p t+(3*b+(r+3-(P p*t)%3)%3)*width p t+P p*t

def a (p : CTS.Program) (t : Nat) := put p t 0 (if t%3=2 then 1 else 2)
def b (p : CTS.Program) (t : Nat) := put p t 1 (if t%3=0 then 1 else if t%3=1 then 2 else 0)
def c (p : CTS.Program) (t : Nat) := put p t 2 (if t%3=0 then 0 else 2)
def day (p : CTS.Program) (t u : Nat) := u=a p t ∨ u=b p t ∨ u=c p t

instance (p : CTS.Program) (t u : Nat) : Decidable (day p t u) := by
  unfold day
  infer_instance

def copies (p : CTS.Program) (f : Nat → Bool) (u : Nat) :=
  if day p (index p u) u then f (index p u) else false

variable {p : CTS.Program} {t u v : Nat}

theorem interval (p : CTS.Program) (t b r : Nat) :
    base p t+3*b*width p t≤put p t b r ∧ put p t b r<base p t+(3*b+3)*width p t := by
  have g : (r+3-(P p*t)%3)%3≤2 := by omega
  have f := Nat.mul_le_mul_right (width p t) g
  have l := (wide p t).1
  unfold put
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem order (p : CTS.Program) (t : Nat) :
    base p t≤a p t ∧ a p t<b p t ∧ b p t<c p t ∧ c p t<stop p t ∧ stop p t≤base p (t+1) := by
  have i := interval p t 0 (if t%3=2 then 1 else 2)
  have j := interval p t 1 (if t%3=0 then 1 else if t%3=1 then 2 else 0)
  have k := interval p t 2 (if t%3=0 then 0 else 2)
  have l := (band p t).1
  unfold a b c
  exact ⟨by omega,by omega,by omega,by omega,ordered p t⟩

theorem modulo (p : CTS.Program) (t b r : Nat) (h : r<3) : put p t b r%3=r := by
  rw [put,Nat.add_mod,Nat.add_mod (base p t),(band p t).2,Nat.mul_mod _ (width p t),
    (wide p t).2.1,Nat.mul_one]
  omega

theorem residues (p : CTS.Program) (t : Nat) :
    a p t%3=(if t%3=2 then 1 else 2) ∧
    b p t%3=(if t%3=0 then 1 else if t%3=1 then 2 else 0) ∧
    c p t%3=(if t%3=0 then 0 else 2) :=
  ⟨modulo _ _ _ _ (by split <;> omega),modulo _ _ _ _ (by split <;> first | omega | split <;> omega),
    modulo _ _ _ _ (by split <;> omega)⟩

theorem repeatDate (p : CTS.Program) (t b r : Nat) :
    ∃m,put p t b r=P p*(t+4^stage t*m) := by
  obtain ⟨d,e⟩ := (factor p).1
  let z := 9*(t+1)+(3*b+(r+3-(P p*t)%3)%3)
  refine ⟨d*z,?_⟩
  have f : put p t b r=P p*t+z*width p t := by
    rw [put,base,show z=9*(t+1)+(3*b+(r+3-(P p*t)%3)%3) by rfl,Nat.add_mul (9*(t+1)),Nat.add_comm _ (P p*t)]
  rw [f,width,e,Nat.mul_add (P p) t,Nat.mul_comm z,Nat.mul_assoc (P p) d,
    Nat.mul_comm d (4^stage t),Nat.mul_assoc,Nat.mul_assoc]

theorem later (p : CTS.Program) (t u : Nat) (h : t≤u) : base p t≤base p u := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step u _ ih =>
    have := order p u
    change base p t≤base p (u+1)
    omega

theorem within (e : day p t u) :
    base p t≤u ∧ u<stop p t ∧ index p u=t := by
  have := order p t
  unfold day at e
  exact ⟨by omega,by omega,decode (by omega) (by omega)⟩

theorem value (f : Nat → Bool) (e : day p t u) : copies p f u=f t := by
  rw [copies,(within e).2.2,if_pos e]

theorem high {f : Nat → Bool} (e : copies p f u=true) :
    day p (index p u) u ∧ f (index p u)=true := by
  unfold copies at e
  split at e
  · exact ⟨by assumption,e⟩
  contradiction

theorem region {f : Nat → Bool} (e : copies p f u=true) (l : base p t≤u)
    (r : u<base p (t+1)) : day p t u ∧ f t=true := by
  obtain ⟨h,k⟩ := high e
  have y := within h
  have z : index p u=t := by
    by_cases g : index p u<t
    · have := later p (index p u+1) t g
      have := ordered p (index p u)
      omega
    by_cases d : t<index p u
    · have := later p (t+1) (index p u) d
      omega
    omega
  rw [z] at h k
  exact ⟨h,k⟩

end Rule30.TrackQuorum.Triple

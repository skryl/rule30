import Rule30.PentaTollStationUniversal

/-! Make the line delay independent of the input by spreading
successive generations farther apart. The gaps expand, while
the order and label of every occupied slot are unchanged. -/
namespace Rule30.Penta.Toll.Station.Driver
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def commonLine (c : Pitch.Code Q) : Line where
  D := Pitch.width c.size
  N := c.size
  pos := Nat.mul_pos (by decide) (Nat.zero_lt_of_lt c.large)
  delay := Nat.zero_lt_of_lt c.large

def shared : Line := commonLine u.c

def embed (j : Nat) : Nat :=
  if j<u.N then u.N+j else
    u.c.size + u.D*embed ((j-u.N)/u.D) + (j-u.N)%u.D
termination_by j
decreasing_by exact Pitch.earlier u.c u.s (by assumption)

theorem starts (j : Nat) (g : j<u.N) : u.embed j=u.N+j := by
  rw [embed,if_pos g]

theorem begin : u.embed 0=u.N := by
  rw [u.starts 0 u.line.delay,Nat.add_zero]

theorem follows (j h : Nat) (l : h<u.D) :
    u.embed (u.N+u.D*j+h)=u.c.size+u.D*u.embed j+h := by
  rw [embed,if_neg (by omega),Nat.add_assoc u.N,Nat.add_sub_cancel_left,
    (u.index j h l).1,(u.index j h l).2]

theorem splitLater (k : Nat) (g : u.N≤k) : ∃j h,k=u.N+u.D*j+h ∧ h<u.D := by
  obtain ⟨j,h,e,l⟩ := u.splitTurn (k-u.N)
  exact ⟨j,h,by omega,l⟩

theorem separation (k : Nat) : u.embed k<u.embed (k+1) := by
  have d := u.wide
  have p : 0<u.N := u.line.delay
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : k<u.N
    · rw [u.starts k q]
      by_cases b : k+1<u.N
      · rw [u.starts _ b];omega
      rw [show k+1=u.N+u.D*0+0 by rw [Nat.mul_zero];omega,u.follows _ _ u.pos,u.begin]
      have := Nat.mul_le_mul_right u.N d
      omega
    obtain ⟨j,h,rfl,l⟩ := u.splitLater k (by omega)
    rw [u.follows _ _ l,Nat.add_assoc _ h 1]
    by_cases b : h+1<u.D
    · rw [u.follows _ _ b];omega
    rw [show u.N+u.D*j+(h+1)=u.N+u.D*(j+1)+0 by rw [Nat.mul_succ];omega,
      u.follows _ _ u.pos]
    have := Nat.le_mul_of_pos_left j u.pos
    have e := Nat.mul_le_mul_left u.D (show u.embed j+1≤u.embed (j+1) from ih j (by omega))
    rw [Nat.mul_succ] at e
    omega

theorem strict {j k : Nat} (g : j<k) : u.embed j<u.embed k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : j=k
    · rw [e];exact u.separation k
    exact Nat.lt_trans (ih (by omega)) (u.separation k)

theorem injective {j k : Nat} (g : u.embed j=u.embed k) : j=k := by
  rcases Nat.lt_trichotomy j k with a|a|a
  · exact ((Nat.ne_of_lt (u.strict a)) g).elim
  · exact a
  exact ((Nat.ne_of_lt (u.strict a)) g.symm).elim

theorem lower (j : Nat) : u.N+j≤u.embed j := by
  induction j with
  | zero => simp [u.begin]
  | succ j ih => have := u.separation j;omega

theorem token (k : Nat) : u.label (u.embed k)=u.label k := by
  have e : u.N=u.c.size*(Triad.beginAt u.s).length := Pitch.lengthStart _ _
  unfold label Pitch.letter
  by_cases g : k<u.N
  · rw [u.starts _ g,e,Nat.mul_add_mod]
  obtain ⟨j,h,rfl,l⟩ := u.splitLater k (by omega)
  rw [u.follows _ _ l,e,D,Pitch.width,Nat.mul_comm 20]
  simp only [Nat.mul_assoc,Nat.add_assoc,Nat.mul_add_mod,Nat.add_mod_left]

end Rule30.Penta.Toll.Station.Driver

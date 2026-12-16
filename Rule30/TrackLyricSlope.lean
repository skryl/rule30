import Rule30.TrackLyricRays

/-! The crossing obstruction includes every nondecreasing track
which falls arbitrarily far behind the right front. In particular,
it includes all fixed sites and rational velocities in [0,1). -/
namespace Rule30.TrackLyric.Rays
set_option Elab.async false
set_option maxHeartbeats 850000

def falls (site : Nat → Int) :=
  ∀cut : Nat,∀i : Int,∃t : Nat,cut≤t ∧ site t≤i+t

theorem eastward {site : Nat → Int} (mono : ∀t,site t≤site (t+1)) (far : falls site) :
    crosses site := by
  intro cut
  refine ⟨site cut-cut,?_⟩
  intro j l
  obtain ⟨t,p,q⟩ := far cut j
  induction t with
  | zero =>
    rw [show cut=0 by omega] at l ⊢
    exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases a : t+1=cut
    · subst cut;exact ⟨t+1,by omega,by omega⟩
    by_cases b : site t≤j+t
    · exact ih (by omega) b
    have r := mono t
    exact ⟨t+1,by omega,by omega⟩

def line (a b d : Nat) (c : Int) (t : Nat) : Int := ↑((a*t+d)/b)+c

theorem rational (a b d : Nat) (c : Int) (l : a<b) : crosses (line a b d c) := by
  apply eastward
  · intro t
    have u : (a*t+d)/b≤(a*(t+1)+d)/b := (Nat.le_div_iff_mul_le (by omega)).mpr
      (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_right
        (Nat.mul_le_mul_left a (Nat.le_succ t)) d))
    unfold line
    omega
  intro cut i
  let q := cut+(c-i).toNat+d+1
  have s : a*q+q≤b*q := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right q l
  have r : (a*(b*q)+d)/b≤a*q+d := by
    rw [Nat.mul_left_comm,Nat.mul_add_div (show 0<b by omega)]
    exact Nat.add_le_add_left (Nat.div_le_self _ _) _
  have u : ↑cut+((c-i).toNat:Int)+d+1=↑q := by unfold q;omega
  exact ⟨b*q,by omega,by unfold line;omega⟩

theorem noLine (a b d : Nat) (c : Int) (l : a<b) (cut : Nat) (value : Bool) :
    ¬∀p s,(∃t,cut≤t ∧ read (line a b d c) (Epoch.cm p s) t=value) → Two.CM.Terminates p s :=
  unsound (rational a b d c l) _ _

theorem stationary (i : Int) : crosses (fun _ => i) :=
  eastward (fun _ => Int.le_refl _) (fun cut j => ⟨cut+(i-j).toNat,by omega,by omega⟩)

/-- If every sufficiently deep ray is revisited arbitrarily late,
at least one looping instance reports arbitrarily late. -/
theorem repeats {site : Nat → Int}
    (h : ∃k : Int,∀j : Int,j≤k → ∀cut : Nat,∃t : Nat,cut≤t ∧ site t=j+t)
    (value : Bool) :
    ∃n : Nat,∀cut : Nat,∃t : Nat,cut≤t ∧ read site (board n) t=value := by
  obtain ⟨k,r⟩ := h
  obtain ⟨m,n,b,c⟩ := separate k
  apply Classical.byContradiction
  intro none
  have quiet (i : Nat) : ∃cut : Nat,∀t,cut≤t → read site (board i) t≠value := by
    apply Classical.byContradiction
    intro bad
    apply none
    refine ⟨i,fun cut => ?_⟩
    apply Classical.byContradiction
    intro no
    exact bad ⟨cut,fun t a z => no ⟨t,a,z⟩⟩
  obtain ⟨s,e⟩ := quiet m
  obtain ⟨t,f⟩ := quiet n
  apply b
  apply recovers (fun j a => r j a (s+t)) c
  intro u l
  have a := e u (by omega)
  have z := f u (by omega)
  cases value <;> simp_all

end Rule30.TrackLyric.Rays

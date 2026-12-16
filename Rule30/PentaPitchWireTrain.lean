import Rule30.PentaPitchWire

/-! A westward 39-phase marker. A periodic train gates the return
registers. A distinguished member of the train reads the raw source. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

abbrev Track := Fin 39 → Row

def marker (P t u : Nat) (i : Int) :=
  let j := -1-i-↑(min u 18)
  decide (j%18=0 ∧ (↑t-(39*(j/18)+8+↑u))%↑P=0)

def paint (P t : Nat) : Track := fun u i => marker P t u.val i
def next (z : Track) : Track := fun u i =>
  if h : u.val=0 then z 38 i
  else z ⟨u.val-1,by omega⟩ (if u.val≤18 then i+1 else i)

theorem lit (P t u : Nat) (i : Int) : marker P t u i=true ↔
    ∃k q : Int,i= -18*k-1-↑(min u 18) ∧ ↑t=39*k+8+↑u+↑P*q := by
  simp only [marker,decide_eq_true_eq]
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨q,h⟩ := Int.dvd_of_emod_eq_zero e
    exact ⟨(-1-i-↑(min u 18))/18,q,by omega,by omega⟩
  rintro ⟨k,q,b,e⟩
  refine ⟨by omega,?_⟩
  exact Int.emod_eq_zero_of_dvd ⟨q,by omega⟩

theorem forward (P t u : Nat) (i : Int) :
    marker P (t+1) (u+1) i=marker P t u (if u<18 then i+1 else i) := by
  apply Bool.eq_iff_iff.mpr
  rw [lit,lit]
  constructor <;> rintro ⟨k,q,a,b⟩ <;> refine ⟨k,q,?_,by omega⟩
  · split <;> omega
  split at a <;> omega

theorem wrap (P t : Nat) (i : Int) : marker P (t+1) 0 i=marker P t 38 i := by
  apply Bool.eq_iff_iff.mpr
  rw [lit,lit]
  constructor <;> rintro ⟨k,q,a,b⟩
  · exact ⟨k-1,q,by omega,by omega⟩
  exact ⟨k+1,q,by omega,by omega⟩

theorem moves (P t : Nat) : next (paint P t)=paint P (t+1) := by
  funext u i
  obtain ⟨u,a⟩ := u
  cases u with
  | zero => exact (wrap _ _ _).symm
  | succ u =>
    simp only [next,paint,Nat.succ_ne_zero,dif_neg,Nat.add_sub_cancel,forward]
    by_cases e : u<18
    · simp [e,show u+1≤18 by omega]
    simp [e,show ¬u+1≤18 by omega]

theorem periodic (P t u : Nat) (i : Int) :
    marker P t u (i-18*↑P)=marker P t u i := by
  apply Bool.eq_iff_iff.mpr
  rw [lit,lit]
  constructor <;> rintro ⟨k,q,a,b⟩
  · exact ⟨k-↑P,q+39,by omega,by rw [Int.mul_add];omega⟩
  exact ⟨k+↑P,q-39,by omega,by rw [Int.mul_sub];omega⟩

theorem first (i : Int) (u : Fin 39) :
    paint 0 0 u i=true ↔ i= -1 ∧ u.val=31 := by
  rw [paint,lit]
  constructor
  · rintro ⟨k,q,a,b⟩
    simp at b;omega
  rintro ⟨rfl,e⟩
  exact ⟨-1,0,by omega,by omega⟩

theorem selected (P t u : Nat) (i : Int) (e : marker 0 t u i=true) :
    marker P t u i=true := by
  obtain ⟨k,q,a,b⟩ := (lit _ _ _ _).mp e
  exact (lit _ _ _ _).mpr ⟨k,0,a,by simp_all⟩

theorem alone (P t : Nat) (i : Int) (l : 63≤P)
    {u v : Fin 39} (a : paint P t u i=true) (b : paint P t v i=true) : u=v := by
  obtain ⟨k,q,y,z⟩ := (lit _ _ _ _).mp a
  obtain ⟨j,r,f,g⟩ := (lit _ _ _ _).mp b
  by_cases e : q<r
  · have h := Int.mul_le_mul_of_nonneg_left (show q+1≤r by omega)
      (show 0≤(↑P:Int) by omega)
    rw [Int.mul_add,Int.mul_one] at h
    omega
  by_cases e : r<q
  · have h := Int.mul_le_mul_of_nonneg_left (show r+1≤q by omega)
      (show 0≤(↑P:Int) by omega)
    rw [Int.mul_add,Int.mul_one] at h
    omega
  have : q=r := by omega
  subst r;omega

end Rule30.Penta.Pitch.Wire.Train

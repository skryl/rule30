import Rule30.TwoRenewCompareClock

/-!
Decoding arbitrary starts. A pulse identifies the least X date in
the correct Y residue class. If Y is still counting down there, the
first actual joint date is the first lift by lcm(p,q) reaching Y.
Only the decoder uses the joint period.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five.Latch.Once (pulse)

def raiseTo (l n y : Nat) := if y≤n then n else n+l*((y-n-1)/l+1)
def position (b t : Nat) := t/(13*stride (width b))
def decode (a b x y t : Nat) :=
  raiseTo (Nat.lcm (a+1) (b+1)) (visit a x (position b t)) y

theorem index_event (b i : Nat) : position b (event (width b) i)=i := by
  let n := width b
  have e : 130*n<13*stride n := by unfold stride;omega
  have d : 0<13*stride n := by omega
  change (13*stride n*i+130*n)/(13*stride n)=i
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ d,Nat.div_eq_of_lt e,Nat.zero_add]

theorem raised {l : Nat} (p : 0<l) (n y : Nat) :
    n≤raiseTo l n y ∧ y≤raiseTo l n y ∧ l ∣ raiseTo l n y-n := by
  unfold raiseTo
  split
  · simp_all
  have e := Nat.mod_add_div (y-n-1) l
  have c := Nat.mod_lt (y-n-1) p
  rw [Nat.add_sub_cancel_left,Nat.mul_succ]
  exact ⟨by omega,by omega,Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)⟩

theorem minimal {l n y t : Nat} (p : 0<l) (h : n≤t) (a : y≤t) (d : l ∣ t-n) :
    raiseTo l n y≤t := by
  unfold raiseTo
  split
  · exact h
  obtain ⟨k,e⟩ := d
  have z : (y-n-1)/l<k := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm];omega)
  have := Nat.mul_le_mul_left l z
  change l*((y-n-1)/l+1)≤l*k at this
  omega

theorem joint (a b x y t : Nat) :
    Joint (due a x) (due b y) t ↔ y≤t ∧ Joint (due a x) (due b (y%(b+1))) t := by
  simp only [Joint,marks]
  by_cases l : y≤t
  · have z := Nat.le_trans (Nat.mod_le y (b+1)) l
    rw [difference_mod _ _ _ l,difference_mod _ _ _ z,Nat.mod_mod]
    simp [l,z]
  exact iff_of_false (fun h => l h.2.1) (fun h => l h.1)

theorem lifted {a b x y n : Nat} (h : First (due a x) (due b (y%(b+1))) n) :
    First (due a x) (due b y) (raiseTo (Nat.lcm (a+1) (b+1)) n y) := by
  obtain ⟨l,e,d⟩ := raised (lcm_positive a b) n y
  refine ⟨(joint _ _ _ _ _).mpr ⟨e,(spacing h.1 l).mpr d⟩,?_⟩
  intro t g z
  obtain ⟨q,u⟩ := (joint _ _ _ _ _).mp z
  have c : n≤t := Nat.le_of_not_lt fun w => h.2 t w u
  exact Nat.not_lt_of_ge (minimal (lcm_positive a b) c q ((spacing h.1 c).mp u)) g

theorem decoded {a b x y t : Nat} (h : pulse ((compact a b x y).row []) t) :
    First (due a x) (due b y) (decode a b x y t) := by
  obtain ⟨i,rfl,z⟩ := (reduced _ _ _ _ _).mp h
  rw [decode,index_event]
  exact lifted z

theorem complete (a b x y : Nat) :
    (∃ t, pulse ((compact a b x y).row []) t) ↔
      Halts (step Source.table) (stopped Source.table) (Source.start a b x y) := by
  rw [Source.halts]
  constructor
  · exact fun ⟨t,h⟩ => ⟨_,decoded h⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,c⟩ := earliest ((joint _ _ _ _ _).mp h.1).2
  obtain ⟨i,rfl⟩ := listed c.1.1
  exact ⟨_,(reduced _ _ _ _ _).mpr ⟨i,rfl,c⟩⟩

theorem unique {a b x y t u : Nat} (h : pulse ((compact a b x y).row []) t)
    (g : pulse ((compact a b x y).row []) u) : t=u := by
  obtain ⟨i,rfl,p⟩ := (reduced _ _ _ _ _).mp h
  obtain ⟨j,rfl,q⟩ := (reduced _ _ _ _ _).mp g
  have u := p.unique q
  unfold visit at u
  rw [Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) (Nat.add_left_cancel u)]

theorem lcm (a b t : Nat) :
    pulse ((compact a b a b).row []) t ↔
      ∃ i, t=event (width b) i ∧ (a+1)*(i+1)=Nat.lcm (a+1) (b+1) := by
  rw [direct _ _ _ _ _ (Nat.le_refl _)]
  apply exists_congr
  intro i
  rw [first_period,visit,Nat.mul_succ]
  exact and_congr_right fun _ => by omega

end Rule30.Two.Renewal.Compare

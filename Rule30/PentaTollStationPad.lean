import Rule30.PentaTollStationLift

/-! A translation of the input by N is sufficient. Its
extensions by zeroes are implicit in a single periodic control.
The following stream is only used to verify the installation. -/
namespace Rule30.Penta.Toll.Station.Driver
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def preload (j : Nat) := decide (u.N≤j) && u.initial (j-u.N)
def stream (j : Nat) :=
  (List.range (j+1)).any fun i => decide (u.embed i=j) && u.physical i

theorem past (j : Nat) (a : 2*u.N≤j) : u.preload j=false := by
  simp [preload,u.blank (j-u.N) (by omega)]

theorem supports (j : Nat) :
    u.stream j=true ↔ ∃i,u.embed i=j ∧ u.physical i=true := by
  rw [stream,List.any_eq_true]
  simp only [List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,b⟩
    exact ⟨i,b⟩
  rintro ⟨i,rfl,b⟩
  have := u.lower i
  exact ⟨i,by omega,rfl,b⟩

theorem holds (i : Nat) : u.stream (u.embed i)=u.physical i := by
  apply Bool.eq_iff_iff.mpr
  rw [u.supports]
  constructor
  · rintro ⟨j,e,a⟩
    rwa [u.injective e] at a
  exact fun a => ⟨i,rfl,a⟩

theorem present (j : Nat) :
    u.preload j=true ↔ ∃i,i<u.N ∧ u.embed i=j ∧ u.physical i=true := by
  simp only [preload,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,g⟩
    have l : j-u.N<u.N := by
      apply Nat.lt_of_not_ge
      intro b
      rw [u.blank _ b] at g
      contradiction
    exact ⟨_,l,(u.starts _ l).trans (Nat.add_sub_of_le a),(u.init _ l).trans g⟩
  rintro ⟨i,l,rfl,q⟩
  rw [u.starts i l,Nat.add_sub_cancel_left,←u.init i l,q]
  exact ⟨by omega,rfl⟩

theorem unchanged (a b : Nat) (h : a≤b) (g : ∀k,a≤k → k<b → u.stream k=false) :
    u.acc u.stream b=u.acc u.stream a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases q : b<a
    · rw [show a=b+1 by omega]
    rw [acc,g b (by omega) (by omega),ih (by omega) (by
      intro k l r;exact g k l (by omega))]
    simp

theorem preserved (j : Nat) : u.acc u.stream (u.embed j)=u.phase j := by
  induction j with
  | zero =>
    rw [u.unchanged 0 _ (Nat.zero_le _) ?_];rfl
    intro k _ q
    rw [u.begin] at q
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨i,rfl,_⟩ := (u.supports k).mp g
    have := u.lower i
    omega
  | succ j ih =>
    rw [u.unchanged (u.embed j+1) _ (u.separation j) ?_,acc,ih,u.holds,control,u.token]
    rw [phase,acc];rfl
    intro k a b
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨i,rfl,_⟩ := (u.supports k).mp g
    rcases Nat.lt_trichotomy i j with q|q|q
    · have := u.strict q;omega
    · rw [q] at a;omega
    have e : j+1≤i := q
    rcases Nat.eq_or_lt_of_le e with l|l
    · rw [l] at b;omega
    have := u.strict l;omega

end Rule30.Penta.Toll.Station.Driver

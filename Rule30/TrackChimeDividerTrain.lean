import Rule30.TrackChimeSieveRoute

/-! Pulse arithmetic for a finite-state layer. A serial receiver sees
only the current pulse and its own state. All natural dates, periods
and unbounded pulse counts below are proof devices. -/
namespace Rule30.TrackChime.Divider
set_option Elab.async false
set_option maxHeartbeats 300000

abbrev Wire := Nat → Bool
def Train (f : Wire) (n q : Nat) :=
  0<q ∧ ∀t,f t=true ↔ ∃k,t=n+k*q

def tally (f : Wire) : Nat → Nat
  | 0 => 0
  | t+1 => tally f t+(f t).toNat

def slot (f : Wire) (r : Nat) (h : 0<r) (t : Nat) : Fin r :=
  ⟨tally f t%r,Nat.mod_lt _ h⟩

def choose (f : Wire) (r a : Nat) (t : Nat) := f t && decide (tally f t%r=a)

theorem localSlot (f : Wire) (r : Nat) (h : 0<r) (t : Nat) :
    (slot f r h (t+1)).val=((slot f r h t).val+(f t).toNat)%r := by
  simp only [slot,tally,Nat.mod_add_mod]

theorem localChoice (f : Wire) (r a : Nat) (h : 0<r) (t : Nat) :
    choose f r a t=(f t && decide ((slot f r h t).val=a)) := rfl

theorem silent (f : Wire) (n m : Nat) (e : n≤m) (g : ∀k,n≤k → k<m → f k≠true) :
    tally f m=tally f n := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases y : n=m+1
    · rw [y]
    have r := Bool.eq_false_iff.mpr (g m (by omega) (by omega))
    rw [tally,r,ih (by omega) (fun k a b => g k a (by omega))]
    rfl

variable {f : Wire} {n q : Nat}

theorem Train.start (g : Train f n q) : f n=true :=
  (g.2 n).mpr ⟨0,by omega⟩

theorem Train.earlier (g : Train f n q) {k : Nat} (l : k<n) : f k≠true := by
  intro e
  obtain ⟨_,r⟩ := (g.2 _).mp e
  omega

theorem Train.count (g : Train f n q) (k : Nat) : tally f (n+k*q)=k := by
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,silent f 0 n (by omega) (fun _ _ e => g.earlier e),tally]
  | succ k ih =>
    have v := g.1
    have h : n+k*q+1≤n+(k+1)*q := by rw [Nat.succ_mul];omega
    have e : f (n+k*q)=true := (g.2 _).mpr ⟨k,rfl⟩
    rw [silent _ _ _ h,tally,ih,e]
    · rfl
    intro u a b e
    obtain ⟨j,r⟩ := (g.2 _).mp e
    by_cases y : j≤k
    · have := Nat.mul_le_mul_right q y;omega
    have := Nat.mul_le_mul_right q (show k+1≤j by omega)
    omega

theorem Train.filter (g : Train f n q) {r a : Nat} (h : a<r) :
    Train (choose f r a) (n+a*q) (r*q) := by
  constructor
  · exact Nat.mul_pos (by omega) g.1
  intro t
  rw [choose,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,v⟩
    obtain ⟨k,rfl⟩ := (g.2 _).mp e
    rw [g.count] at v
    refine ⟨k/r,?_⟩
    have z := Nat.mod_add_div k r
    rw [v,Nat.mul_comm r] at z
    rw [←Nat.mul_assoc,Nat.add_assoc,←Nat.add_mul,z]
  rintro ⟨j,rfl⟩
  rw [←Nat.mul_assoc,Nat.add_assoc,←Nat.add_mul]
  exact ⟨(g.2 _).mpr ⟨_,rfl⟩,by rw [g.count,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]⟩

end Rule30.TrackChime.Divider

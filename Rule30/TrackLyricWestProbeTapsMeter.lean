import Rule30.TrackLyricWestProbeTapsWest

/-! Trigger finite ordinals of a periodic physical match. The
meter saturates after all ordinals of interest, so a pulse cannot
be repeated by wrap-around. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def bump {B : Nat} (q : Fin (B+1)) (b : Bool) : Fin (B+1) :=
  ⟨min B (q.val+b.toNat),by omega⟩
def meter (B : Nat) (g : Nat → Bool) : Nat → Fin (B+1)
  | 0 => ⟨0,Nat.succ_pos _⟩
  | t+1 => bump (meter B g t) (g t)
def report (B : Nat) (g : Nat → Bool) (t : Nat) (n : Fin B) :=
  g t && decide ((meter B g t).val=n.val)

variable {A B r t : Nat} {g : Nat → Bool}

theorem divides (l : r<A) (t : Nat) :
    A ∣ t+(A-1-r)+1 ↔ t%A=r := by

  rw [Nat.dvd_iff_mod_eq_zero,show t+(A-1-r)+1=t+(A-r) by omega,←Nat.mod_add_mod]
  have a := Nat.mod_lt t (show 0<A by omega)
  by_cases b : t%A<r
  · rw [Nat.mod_eq_of_lt (by omega : t%A+(A-r)<A)];omega
  rw [show t%A+(A-r)=A+(t%A-r) by omega,Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega : t%A-r<A)]
  omega

theorem reading (h : ∀t,g t=true ↔ t%A=r) (l : r<A) (B t : Nat) :
    (meter B g t).val=min B ((t+(A-1-r))/A) := by
  induction t with
  | zero =>
    rw [Nat.zero_add,Nat.div_eq_of_lt (by omega),Nat.min_zero];rfl
  | succ t ih =>
    rw [meter,bump]
    dsimp only
    rw [ih,show t+1+(A-1-r)=t+(A-1-r)+1 by omega,Nat.succ_div]
    by_cases a : g t=true
    · rw [if_pos ((divides l t).mpr ((h _).mp a)),a,Bool.toNat_true];omega
    rw [if_neg (mt (fun e => (h t).mpr ((divides l t).mp e)) a),Bool.eq_false_iff.mpr a]
    simp

theorem numbered (h : ∀t,g t=true ↔ t%A=r) (l : r<A) (t : Nat) (n : Fin B) :
    report B g t n=true ↔ t=A*n.val+r := by
  rw [report,Bool.and_eq_true,decide_eq_true_eq,reading h l,h]
  have p : 0<A := by omega
  have d (q : Nat) : (A*q+r+(A-1-r))/A=q := by
    rw [show A*q+r+(A-1-r)=A*q+(A-1) by omega,Nat.mul_add_div p,
      Nat.div_eq_of_lt (by omega),Nat.add_zero]
  constructor
  · rintro ⟨e,u⟩
    have k := Nat.div_add_mod t A
    rw [e] at k
    have y := d (t/A)
    rw [k] at y
    rw [y] at u
    have : t/A=n.val := by omega
    rw [this] at k;exact k.symm
  intro e
  rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt l,d]
  omega

def readings (v : Cache) (m t : Nat) := check v (4*2^(m+1)+t) 0

theorem periodic {v : Cache} {m d S : Nat} (a : stored v m d S)
    (l : 2^m≤S) (u : S+2*site m≤4*2^(m+1)) (t : Nat) :
    readings v m t=true ↔ t%2^(m+1)=d%2^(m+1) := by
  rw [readings,compareAge a l (by omega),Nat.mul_comm 4,Nat.mul_add_mod]

theorem timed {v : Cache} {m d S : Nat} (a : stored v m d S)
    (l : 2^m≤S) (u : S+2*site m≤4*2^(m+1)) (t : Nat) (n : Fin B) :
    report B (readings v m) t n=true ↔
      4*2^(m+1)+t=(4+n.val)*2^(m+1)+d%2^(m+1) := by
  rw [numbered (periodic a l u) (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.add_mul,Nat.add_assoc,Nat.add_left_cancel_iff,Nat.mul_comm n.val]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple

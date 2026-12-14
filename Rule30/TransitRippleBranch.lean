import Rule30.TransitRippleLevel

/-!
The conditional write at level i is the input of the same circuit
at level i+1. When the source writes one the scanner crosses the
target on this launch. When it writes zero the scanner stops and
the held target is read by the following launch at this level.
-/
namespace Rule30.Transit.Ripple.Level
open HeadContact (Train probe write Reaches Stops)

def accesses (e : Train) (i k j : Nat) :=
  Reaches (launch e i k) e.site (e.distance j)

variable (e : Train) (i k : Nat)

theorem pass (m : Nat) :
    command e i (2*m)=true ∧
    target e i (2*m)=source e (i+1) m ∧
    target e i (2*m+1)=command e (i+1) m := by
  rw [(written e i _).1,(written e (i+1) _).1,
    source.bit,source.bit,target.even,target.odd]
  simp [odd]

theorem hold (m : Nat) :
    command e i (2*m+1)=false ∧
    target e i (2*m+1)=target e i (2*m+1+1) ∧
    target e i (2*m+1+1)=source e (i+1) (m+1) := by
  rw [(written e i _).1,source.bit,source.bit,show 2*m+1+1=2*(m+1) by omega,
    target.odd,target.even,odd.next m]
  simp [odd,show (2*m+1)%2=1 by omega]

theorem route :
    accesses e i k (i+1) ↔ command e i k=true := by
  rw [accesses,launch,e.scheduled,(written e i k).1,source.bit,Nat.pow_succ]
  have p := Nat.two_pow_pos i
  have a : 2^i*2 ∣ 2^i*k ↔ 2∣k :=
    ⟨Nat.dvd_of_mul_dvd_mul_left p,Nat.mul_dvd_mul_left _⟩
  rw [a,Nat.dvd_iff_mod_eq_zero,odd]
  simp;omega

/-- The target output is literally the crossing write of the
second level on the same launch, including at an unbounded gap. -/
theorem write_now (go : command e i k=true) :
    target e i k=probe (launch e i k) e.site (e.distance (i+1)) ∧
    target e i (k+1)=write (launch e i k) e.site (e.distance (i+1)) := by
  rw [(written e i _).1,source.bit,odd] at go
  simp at go
  obtain ⟨m,rfl⟩ : 2∣k := Nat.dvd_of_mod_eq_zero (by omega)
  rw [even,(pass e i m).2.1,(pass e i m).2.2,source.bit,launch,e.read]
  exact ⟨rfl,rfl⟩

/-- The complementary branch. At the next launch the input of
the second level is exactly the held target. -/
theorem write_later (stay : command e i k=false) :
    Stops (launch e i k) e.site (e.distance i) ∧
    target e i k=target e i (k+1) ∧
    target e i (k+1)=probe (launch e i (k+1)) e.site (e.distance (i+1)) := by
  rw [(written e i _).1,source.bit,odd] at stay
  simp at stay
  obtain ⟨m,rfl⟩ : ∃ m, k=2*m+1 := ⟨k/2,by omega⟩
  have t := hold e i m
  refine ⟨e.stop i m,t.2.1,t.2.2.trans ?_⟩
  rw [show 2*m+1+1=2*(m+1) by omega,even,source.bit,launch,e.read]
  rfl

/-- The two newly written bits jointly control the next access. -/
theorem onward :
    accesses e i k (i+2) ↔ command e i k=true ∧ target e i (k+1)=true := by
  by_cases go : command e i k=true
  · have h := go
    rw [(written e i _).1,source.bit,odd] at h
    simp at h
    obtain ⟨m,rfl⟩ : 2∣k := Nat.dvd_of_mod_eq_zero (by omega)
    rw [and_iff_right go,(pass e i m).2.2,← route,accesses,accesses,even]
  rw [iff_false_intro go,false_and,iff_false]
  intro more
  exact go ((route e i k).mp (fun j lo hi =>
    more j lo (Nat.lt_trans hi (e.increasing (Nat.lt_succ_self (i+1))))))

end Rule30.Transit.Ripple.Level

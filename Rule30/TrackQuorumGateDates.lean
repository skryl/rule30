import Rule30.TrackQuorumGate

/-! Exactly one data appointment for each lower rank and one
terminal appointment. The receiver can see no other high. -/
namespace Rule30.TrackQuorum.Gate
open Rotor.Front.Pair.Compass
open Queue (panel)
open Triple (P scale)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def width (p : CTS.Program) (n : Nat) := scale p*4^(n/2+1)
def delay (n r : Nat) := 2^(n+1)-r%2^(n+1)
def shift (n r i : Nat) := if i=n then delay n r+2^n else delay n r
def target (n i : Nat) := if i=n then 1 else 2
def date (p : CTS.Program) (n r i : Nat) :=
  let d := P p*shift n r i
  let m := (target n i+3-d%3)%3
  d+(3*i+m)*width p n

def number (p : CTS.Program) (n u : Nat) := u/(3*width p n)
def assigned (p : CTS.Program) (n r u : Nat) :=
  number p n u≤n ∧ u=date p n r (number p n u)
instance (p : CTS.Program) (n r u : Nat) : Decidable (assigned p n r u) := by
  unfold assigned;infer_instance

theorem band (p : CTS.Program) (n : Nat) :
    P p*2^(n+1) ∣ width p n ∧ 4*(P p*2^(n+1))≤width p n ∧
      width p n≤16*(P p*2^(n+1)) ∧ width p n%3=1 := by
  obtain ⟨d,l,h,e⟩ := Triple.factor p
  have a : 2^(n+1)≤4^(n/2+1) := by
    rw [←show 2^(2*(n/2+1))=4^(n/2+1) from Nat.pow_mul 2 2 _]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 4^(n/2+1)≤2^(n+1)*2 := by
    rw [←show 2^(2*(n/2+1))=4^(n/2+1) from Nat.pow_mul 2 2 _,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · unfold width
    rw [←show 2^(2*(n/2+1))=4^(n/2+1) from Nat.pow_mul 2 2 _]
    exact Nat.mul_dvd_mul d (Nat.pow_dvd_pow _ (by omega))
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul l a
  · have t := Nat.mul_le_mul h b
    rw [←Nat.mul_assoc,Nat.mul_assoc 8] at t
    unfold width
    omega
  rw [width,Nat.mul_mod,e,TrackPairRead.Serial.one]

theorem room (p : CTS.Program) (n r i : Nat) : P p*shift n r i<width p n := by
  have g := Nat.two_pow_pos n
  have a : shift n r i<2^(n+1)*4 := by
    unfold shift delay
    rw [Nat.pow_succ]
    split <;> omega
  have b := Nat.mul_lt_mul_of_pos_left a (Triple.positive p)
  rw [←Nat.mul_assoc,Nat.mul_comm _ 4] at b
  exact Nat.lt_of_lt_of_le b (band p n).2.1

theorem placed (p : CTS.Program) (n r i : Nat) :
    i*(3*width p n)≤date p n r i ∧ date p n r i<(i+1)*(3*width p n) := by
  have a := room p n r i
  have b := Nat.mul_le_mul_right (width p n) (show (target n i+3-P p*shift n r i%3)%3≤2 by omega)
  unfold date
  dsimp only
  rw [Nat.add_mul,Nat.succ_mul i,←Nat.mul_assoc i,Nat.mul_comm i 3]
  omega

theorem slot (p : CTS.Program) (n r i : Nat) : number p n (date p n r i)=i := by
  have h : 0<3*width p n := by have := room p n r i;omega
  have u := (Nat.le_div_iff_mul_le h).mpr (placed p n r i).1
  have v := (Nat.div_lt_iff_lt_mul h).mpr (placed p n r i).2
  unfold number;omega

theorem increasing (p : CTS.Program) (n r i j : Nat) (l : i<j) :
    date p n r i<date p n r j :=
  Nat.lt_of_lt_of_le (placed _ _ _ _).2
    (Nat.le_trans (Nat.mul_le_mul_right _ l) (placed _ _ _ _).1)

theorem residue (p : CTS.Program) (n r i : Nat) : date p n r i%3=target n i := by
  have h : target n i<3 := by unfold target;split <;> omega
  unfold date
  dsimp only
  rw [Nat.add_mod,Nat.mul_mod _ (width p n),(band p n).2.2.2,Nat.mul_one]
  omega

theorem phase (p : CTS.Program) (n r i : Nat) :
    ∃m,date p n r i=P p*(shift n r i+2^(n+1)*m) := by
  obtain ⟨k,e⟩ := (band p n).1
  let a := 3*i+(target n i+3-P p*shift n r i%3)%3
  refine ⟨k*a,?_⟩
  change P p*shift n r i+a*width p n=_
  rw [e,Nat.mul_comm a,Nat.mul_assoc (P p*2^(n+1)),Nat.mul_assoc (P p),←Nat.mul_add]

theorem bound (p : CTS.Program) (n r : Nat) :
    date p n r n<48*(P p*2^(n+1))*(n+1) := by
  have h := Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_left 3 (band p n).2.2.1)
  rw [←Nat.mul_assoc 3,Nat.mul_comm (n+1) (3*16*(P p*2^(n+1)))] at h
  exact Nat.lt_of_lt_of_le (placed _ _ _ _).2 h

end Rule30.TrackQuorum.Gate

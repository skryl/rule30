import Rule30.TrackPairReadSnapshotPrefix

/-! Each octal digit of the Queue word is even, including a blank.
Consequently only the second and third taps of each triple can
witness a first disagreement. The reads all use the same row. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (Panel panel body)
open Pulse (Word)
open TrackFlag.Walk (valid wins index plan date cycle exponent)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {p : CTS.Program} {w : Word} {e : Nat}

theorem evenDigit (d : Nat) (u w : Word) (r s : Nat)
    (a : body u+height d*r=body w+height d*s) : r%2=s%2 := by
  induction d generalizing u w with
  | zero =>
    have := Queue.twice u
    have := Queue.twice w
    rw [show height 0=1 by rfl,Nat.one_mul,Nat.one_mul] at a
    omega
  | succ d ih =>
    rw [up,Nat.mul_assoc 8,Nat.mul_assoc 8] at a
    cases u with
    | nil =>
      cases w with
      | nil =>
        apply ih [] []
        simp only [body] at *
        omega
      | cons b w =>
        rw [body,body] at a
        cases b <;> simp [Bool.toNat] at a <;> omega
    | cons b u =>
      cases w with
      | nil =>
        rw [body,body] at a
        cases b <;> simp [Bool.toNat] at a <;> omega
      | cons c w =>
        apply ih u w
        rw [body,body] at a
        cases b <;> cases c <;> simp [Bool.toNat] at a <;> omega

theorem invisible (g : valid p e) (h : possible p e) (j k : Nat)
    (u : j<precision p e) (r : j%3=0) (a : index p w e=2^j*k) : k%2=0 := by
  have z := shift g h w
  have y : 2^(j+1) ∣ 3*cycle e :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (Nat.le_trans u (reduced g))) _
  obtain ⟨v,b⟩ := y
  rw [Nat.pow_succ,Nat.mul_assoc] at b
  have f : height (j/3)=2^j := by rw [height,show 3*(j/3)=j by omega]
  have l := evenDigit (j/3) (initial p e) w k (2*v) (by rw [f,←a,←b];omega)
  omega

def pairCheck (q : Panel) (x : Row) (m : Nat) :=
  ∀i,i≤m → x (q.tap (3*i+1))=false ∧ x (q.tap (3*i+2))=false

theorem sufficient (g : valid p e) (h : possible p e)
    (a : pairCheck (panel p) ((panel p).stream (index p w e)) (initial p e).length) :
    ∀n,n≤precision p e → 2^n ∣ index p w e := by
  intro n u
  induction n with
  | zero => simp
  | succ j ih =>
    obtain ⟨k,b⟩ := ih (by omega)
    have v : k%2=0 := by
      by_cases z : j%3=0
      · exact invisible g h j k u z b
      have m : j/3≤(initial p e).length := by unfold precision at u;omega
      have y := a (j/3) m
      have t : (panel p).stream (index p w e) ((panel p).tap j)=false := by
        rcases (show 3*(j/3)+1=j ∨ 3*(j/3)+2=j by omega) with r|r
        · rw [r] at y;exact y.1
        rw [r] at y;exact y.2
      rw [b,(panel p).active,decide_eq_false_iff_not] at t
      omega
    exact ⟨k/2,by rw [b,Nat.pow_succ,Nat.mul_assoc,show 2*(k/2)=k by omega]⟩

theorem twoPerDigit (g : valid p e) :
    (possible p e ∧ pairCheck (panel p) (Ruler.frame ((Queue.code p).row w) (date p e))
      (initial p e).length) ↔ wins p w e := by
  rw [TrackFlag.Walk.snapshot]
  constructor
  · rintro ⟨h,a⟩
    exact (target g h).mp (sufficient g h a _ (Nat.le_refl _))
  intro h
  have y := ((expected ..).mp h).1
  have u := (low (panel p) _ _).mpr ((target g y).mpr h)
  refine ⟨y,?_⟩
  intro i l
  exact ⟨u _ (by unfold precision;omega),u _ (by unfold precision;omega)⟩

end Rule30.TrackPairRead.Snapshot

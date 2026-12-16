import Rule30.TrackLyricWestStationTable

/-! A precise restriction on replacing the correction by a smaller
clock. Here the reader must recover a cleared tap from its one
stationary crossing bit on every phase of the panel orbit. This
does not assume that every phase is reached by a particular compiler. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1300

def recovers (p : CTS.Program) (i n : Nat) (f : Bool → Bool) :=
  let a := Queue.panel p
  ∀u,2^i ∣ u+n → f (book p i u)=a.after (a.stream u) n (a.tap i)

theorem phase (i n : Nat) : before i n+n=2^i*(2*(n/2^(i+1)+1)) := by
  rw [cycle,Nat.pow_succ,Nat.mul_assoc]

theorem only (p : CTS.Program) (i n : Nat) (f : Bool → Bool) :
    recovers p i n f ↔ f=project p i n := by
  constructor
  · intro h
    let v := before i n
    have r : 2^i ∣ v+n := ⟨_,phase i n⟩
    have g : 2^i ∣ v+2^i*1+n := by
      rw [Nat.add_right_comm];exact Nat.dvd_add r (Nat.dvd_mul_right ..)
    have a := (h v r).trans (restore p r).symm
    have b := (h _ g).trans (restore p g).symm
    change f (book p i v)=project p i n (book p i v) at a
    change f (book p i (v+2^i*1))=project p i n (book p i (v+2^i*1)) at b
    rw [shift,decide_eq_true (by decide),Bool.xor_true] at b
    funext x
    cases e : book p i v <;> rw [e] at a b <;> cases x <;> first | exact a | exact b
  rintro rfl u h
  exact restore p h

theorem opposite (p : CTS.Program) (i n : Nat) :
    reference p i (n+2^i)=(!reference p i n) := by
  have e : before i n+(n+2^i)=2^i*(2*(n/2^(i+1)+1)+1) := by
    rw [←Nat.add_assoc,phase,Nat.mul_succ (2^i)]
  have b := restore p ⟨_,e⟩
  dsimp only at b
  rw [(Queue.panel p).clock,e,(Queue.panel p).active,decide_eq_true (by omega)] at b
  change (reference p i n ^^ reference p i (n+2^i))=true at b
  exact (show ∀x y : Bool,(x ^^ y)=true → y=(!x) by decide) _ _ b

theorem periodExact (p : CTS.Program) (i d : Nat) :
    (∀n,reference p i (n+d)=reference p i n) ↔ 2^(i+1) ∣ d := by
  constructor
  · intro h
    by_cases u : d=0
    · rw [u];exact Nat.dvd_zero _
    have many (m : Nat) : reference p i (d*m)=reference p i 0 := by
      induction m with
      | zero => rw [Nat.mul_zero]
      | succ m ih => rw [Nat.mul_succ,h,ih]
    obtain ⟨j,m,e⟩ := Ruler.decompose d (by omega)
    by_cases b : j≤i
    · have a := many (2^(i-j))
      rw [e,Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le b,
        Nat.mul_succ,opposite,←Nat.mul_assoc,←Nat.pow_succ] at a
      have z : reference p i (2^(i+1)*m)=reference p i 0 := by
        simp only [reference,before,Nat.mul_mod_right,Nat.zero_mod]
      rw [z] at a
      simp at a
    rw [e]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rintro ⟨m,rfl⟩ n
  simp only [reference,before,Nat.add_mul_mod_self_left]

theorem clock (p : CTS.Program) (i d : Nat) (f : Nat → Bool → Bool)
    (r : ∀n,recovers p i n (f n)) (h : ∀n,f (n+d)=f n) : 2^(i+1) ∣ d := by
  apply (periodExact p i d).mp
  intro n
  have e := h n
  rw [(only ..).mp (r _),(only ..).mp (r _)] at e
  simpa [project] using congrFun e false

end Rule30.TrackLyric.West.Station

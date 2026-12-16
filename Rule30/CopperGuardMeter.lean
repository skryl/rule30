import Rule30.CopperGuardStrip

/-!
At each fixed positive strobe every physical blank depth gets one
saturating eight-bit counter. There is no supplied old end, launch age
or packet length. The family of possible depths is unbounded.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Queue (Panel)
open Ruler (frame)

def meter (x : Row) (P : Nat) (s : Int) (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let bit := strip (frame x (P*(n+1))) s d
    min 156 (meter x P s d n + if bit then 1 else 0)

def Reading (x : Row) (P : Nat) (s : Int) (t : Nat) :=
  ∃ d, 0<d ∧ meter x P s d (t/P)=155

theorem capacity (x : Row) (P : Nat) (s : Int) (d n : Nat) :
    meter x P s d n≤156 := by
  cases n <;> simp [meter] <;> omega

theorem counted (q : Panel) (a d j : Nat) (f : ∀ r, d≤q.distance r ↔ j≤r) (n : Nat) :
    meter (q.stream a) q.P q.source d n=min 156 (count a (a+n) j) := by
  induction n with
  | zero => simp [meter,count]
  | succ n ih =>
    have e : frame (q.stream a) (q.P*(n+1))=q.stream (a+n+1) := by
      rw [Nat.add_assoc];exact q.clock ..
    have l : a/2^j≤(a+n)/2^j :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
        (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
    rw [meter,e,ih]
    simp only [markDepth q f]
    rw [count,count,←Nat.add_assoc a n 1,Nat.succ_div]
    split <;> omega

theorem interpretation (q : Panel) (a n : Nat) :
    Reading (q.stream a) q.P q.source (q.P*n) ↔ Seen a (a+n) := by
  have z : 0<q.P := q.e.positive q.i
  rw [Reading,Nat.mul_div_cancel_left _ z]
  constructor
  · rintro ⟨d,_,h⟩
    obtain ⟨j,f⟩ := roundUp q d
    rw [counted _ _ _ _ f] at h
    exact ⟨j,by omega⟩
  rintro ⟨j,h⟩
  refine ⟨q.distance j,(q.geometry j).1,?_⟩
  rw [counted q a _ j (fun _ => order q),h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.CopperGuard

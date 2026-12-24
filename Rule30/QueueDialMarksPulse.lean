import Rule30.QueueDialMarksSeed

/-! The observer compares the current gap with a stored gap. A
weak comparison recurs on multiples of the stored period. A
strict comparison skips every other weak pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def threshold (x : Row) (strict : Bool) (q t : Nat) :=
  ∃z,signal x t z ∧ (if strict then q<z else q≤z)

def next (x : Row) (strict : Bool) (q s t : Nat) :=
  s<t ∧ threshold x strict q t ∧ ∀u,s<u → u<t → ¬threshold x strict q u

theorem unique {x : Row} {strict : Bool} {q s t u : Nat} (h : next x strict q s t)
    (g : next x strict q s u) : t=u :=
  Nat.le_antisymm (Nat.le_of_not_gt fun a => h.2.2 _ g.1 a g.2.1)
    (Nat.le_of_not_gt fun a => g.2.2 _ h.1 a h.2.1)

theorem comparison (i r : Nat) (strict : Bool) :
    (if strict then ray i<ray r else ray i≤ray r) ↔ i+strict.toNat≤r := by
  rcases Nat.lt_trichotomy i r with h|h|h
  · have := Kite.ordered h;cases strict <;> simp <;> omega
  · subst r;cases strict <;> simp
  have := Kite.ordered h;cases strict <;> simp <;> omega

theorem divides (i r k : Nat) : 2^i ∣ 2^r*(2*k+1) ↔ i≤r := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨m,u⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 e) h
    rw [Nat.pow_succ,Nat.mul_assoc] at u
    have := Nat.mul_left_cancel (Nat.two_pow_pos _) u;omega
  exact fun h => Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _

def after (n s i : Nat) := s + 2^i - (2^n+s)%2^i

theorem bounds (n s i : Nat) :
    s<after n s i ∧ after n s i≤s+2^i ∧ 2^i∣2^n+after n s i := by
  have e := Nat.mod_lt (2^n+s) (Nat.two_pow_pos i)
  unfold after
  refine ⟨by omega,by omega,?_⟩
  have f := Nat.mod_add_div (2^n+s) (2^i)
  exact ⟨(2^n+s)/2^i+1,by rw [Nat.mul_succ];omega⟩

theorem middle (n s t i : Nat) (a : s<t) (b : t<after n s i) :
    ¬2^i∣2^n+t := by
  rintro ⟨m,g⟩
  obtain ⟨l,y,z,h⟩ := bounds n s i
  have c := Nat.lt_of_mul_lt_mul_left (by omega : 2^i*m<2^i*z)
  have d := Nat.mul_le_mul_left (2^i) (show m+1≤z by omega)
  rw [Nat.mul_succ] at d;omega

variable (n : Nat) (j : Int)

theorem pulse (strict : Bool) (i t : Nat) :
    threshold (field n j) strict (ray i) t ↔ 2^(i+strict.toNat)∣2^n+t := by
  have := Nat.two_pow_pos n
  obtain ⟨r,k,g⟩ := Ruler.decompose (2^n+t) (by omega)
  rw [threshold]
  simp only [raw n j _ r k g,exists_eq_left,comparison]
  rw [g,divides]

theorem first (strict : Bool) (i s t : Nat) :
    next (field n j) strict (ray i) s t ↔ t=after n s (i+strict.toNat) := by
  obtain ⟨l,_,g⟩ := bounds n s (i+strict.toNat)
  have f : next (field n j) strict (ray i) s (after n s (i+strict.toNat)) :=
    ⟨l,(pulse ..).mpr g,fun u a b y => middle _ _ _ _ a b ((pulse ..).mp y)⟩
  exact ⟨fun h => unique h f,fun h => h.symm ▸ f⟩

theorem again (strict : Bool) (i s t : Nat) (g : threshold (field n j) strict (ray i) s) :
    next (field n j) strict (ray i) s t ↔ t=s+2^(i+strict.toNat) := by
  rw [first,after,Nat.mod_eq_zero_of_dvd ((pulse ..).mp g),Nat.sub_zero]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks

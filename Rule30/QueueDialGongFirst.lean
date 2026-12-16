import Rule30.QueueDialPorticoResult

/-! Only equality of a finite moving strip on the first positive return. This trigger uses neither elapsed age nor a computed wait. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit

def first (q : Clock) (j : Nat) (x target : Row) (d : Nat) :=
  0<d ∧ q.matchesAt (frame x d) target j=true ∧
  ∀s,0<s → s<d → q.matchesAt (frame x s) target j=false

def release (j : Nat) (w : Word) := 2^j*(body w+2)
def exposes (q : Clock) (j : Nat) (x : Row) := x (q.tap (j+1))==q.x (q.tap (j+1))

variable (q : Clock) (z : q.P=1)
include z

theorem relative (a d : Nat) :
    frame (q.row a) d=q.row (a+d) := by rw [q.add,z,Nat.one_mul]

theorem self (j a d : Nat) : first q j (q.row a) (q.row a) d ↔ d=2^j := by
  have g (u : Nat) : q.matchesAt (frame (q.row a) u) (q.row a) j=true ↔ 2^j∣u := by
    rw [relative q z];exact q.period ..
  have p := Nat.two_pow_pos j
  constructor
  · rintro ⟨l,r,y⟩
    have s := Nat.le_of_dvd l ((g d).mp r)
    by_cases h : d=2^j
    · exact h
    have e := y (2^j) p (by omega)
    rw [(g _).mpr (Nat.dvd_refl _)] at e;contradiction
  rintro rfl
  refine ⟨p,(g _).mpr (Nat.dvd_refl _),?_⟩
  intro u l f
  exact Bool.eq_false_iff.mpr (fun e => (Nat.not_le_of_lt f) (Nat.le_of_dvd l ((g _).mp e)))

theorem base (j a d : Nat) :
    first q j (q.row a) q.x d ↔ 0<d ∧ d≤2^j ∧ 2^j∣a+d := by
  have g (u : Nat) : q.matchesAt (frame (q.row a) u) q.x j=true ↔ 2^j∣a+u := by
    rw [relative q z,←q.zero,q.residue];simp [Nat.dvd_iff_mod_eq_zero]
  rw [first,g]
  constructor
  · rintro ⟨l,⟨k,e⟩,h⟩
    have p := Nat.two_pow_pos j
    refine ⟨l,?_,k,e⟩
    by_cases y : d≤2^j
    · exact y
    have x := h (d-2^j) (by omega) (by omega)
    have f : 2^j∣a+(d-2^j) := by
      refine ⟨k-1,?_⟩
      rw [Nat.mul_sub,Nat.mul_one];omega
    rw [(g _).mpr f] at x;contradiction
  rintro ⟨l,u,⟨k,e⟩⟩
  refine ⟨l,⟨k,e⟩,?_⟩
  intro t p r
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨b,m⟩ := (g _).mp h
  have f : b<k := Nat.lt_of_mul_lt_mul_left (by omega : 2^j*b<2^j*k)
  have y := Nat.mul_le_mul_left (2^j) (show b+1≤k by omega)
  rw [Nat.mul_succ] at y
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong

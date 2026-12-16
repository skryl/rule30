import Rule30.TrackChimeSlateScan

/-! The one-activation delay also transports a rank increment.
An expiring flag puts it in the same slot used by the writer.
There is no permanent record of which rays have ever fired. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire)
open Sieve (lamp)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def tap (j k : Nat) := origin p w≤k ∧ origin p w+j=(Sieve.field p w).distance k
def beat (j : Nat) : Wire := fun n => on p w n j
def loss (j : Nat) : Wire := fun n => out p w n j
def boost (j n : Nat) := Divider.rack (beat p w j) (loss p w j) n 0

theorem fired (n j : Nat) (g : out p w n j=true) :
    ∃k,tap p w j k ∧ 2^k ∣ n ∧ 0<n := by
  rw [sensing,Bool.and_eq_true,start,decide_eq_true_eq] at g
  have b : 0<n := by
    by_cases f : n=0
    · have e := g.2
      rw [f] at e
      exact (Bool.false_ne_true ((Sieve.noZero _ _ _).symm.trans e)).elim
    omega
  obtain ⟨k,a,e,l⟩ := Sieve.valuation n b
  have u := (Sieve.expired (u:=origin p w+j) (Sieve.unit p w) e l).mp g.2
  refine ⟨k,⟨?_,u⟩,⟨_,e⟩,b⟩
  have h := (Sieve.launches (Sieve.unit p w)).mpr g.1
  have r := (Sieve.present (Sieve.unit p w) e l).mp h
  by_cases v : k<origin p w
  · have := Sieve.strict (Sieve.field p w) v
    omega
  omega

variable {p : CTS.Program} {w : Word} {j k : Nat}

theorem frequency (g : tap p w j k) (n : Nat) :
    beat p w j n=true ↔ 2^k ∣ n := by
  rw [beat,running,Bool.and_eq_true,start,decide_eq_true_eq,g.2]
  constructor
  · exact fun h => (Sieve.launches (Sieve.unit p w)).mp h.2
  exact fun e => ⟨Nat.dvd_trans (Nat.pow_dvd_pow _ g.1) e,(Sieve.launches (Sieve.unit p w)).mpr e⟩

theorem loaded (n j : Nat) (e : boost p w j n=true) : ∃k,tap p w j k := by
  obtain ⟨m,_,v,_⟩ := (Divider.load _ _ _ _).mp e
  have r : out p w m j=true := (Bool.and_eq_true _ _ |>.mp v).2
  obtain ⟨k,a,_⟩ := fired p w m j r
  exact ⟨k,a⟩

theorem jump (g : tap p w j k) {n : Nat} (d : 2^(k+1) ∣ n) (l : 0<n) :
    boost p w j n=true := by
  obtain ⟨a,h⟩ := d
  rw [Nat.pow_succ,Nat.mul_assoc] at h
  have z : 0<a := by
    by_cases b : a=0
    · simp [b] at h;omega
    omega
  let m := 2^k*(2*a-1)
  have f : n=m+2^k := by
    rw [h,show 2*a=2*a-1+1 by omega,Nat.mul_succ]
  have b := Sieve.exactBeat (Nat.two_pow_pos k) (frequency g) (show 2^k ∣ m from ⟨_,rfl⟩)
  rw [←f] at b
  have e : out p w m j=true := by
    rw [sensing,Bool.and_eq_true,start,decide_eq_true_eq]
    exact ⟨Nat.dvd_trans (Nat.pow_dvd_pow 2 g.1) ⟨_,rfl⟩,
      (Sieve.expired (a:=2*a-1) (n:=m) (j:=k) (u:=origin p w+j) (Sieve.unit p w)
        rfl (by omega)).mpr g.2⟩
  refine (Divider.load _ _ _ _).mpr ⟨m,b.1,?_,b.2.2⟩
  rw [Divider.delay,(frequency g m).mpr ⟨_,rfl⟩,Bool.true_and]
  exact e

end Rule30.TrackChime.Slate

import Rule30.CopperGuardBeacon

/-!
The low digits of all later biases agree. A finite moving
parse identifies the genuine rank and its entire encoded tape
despite the varying bias. The parser is uniform in rank.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock)
open Queue.Binary (age bits capacity)

theorem cancel {r a b m : Nat} :
    (r+a)%m=(r+b)%m ↔ a%m=b%m := by
  constructor
  · intro e
    have u := Nat.mod_add_div (r+a) m
    have v := Nat.mod_add_div (r+b) m
    rw [e] at u
    have z : a+m*((r+b)/m)=b+m*((r+a)/m) := by omega
    rw [←Nat.add_mul_mod_self_left a m ((r+b)/m),z,Nat.add_mul_mod_self_left]
  intro e
  rw [←Nat.add_mod_mod,←Nat.add_mod_mod r b,e]

variable (c : Clock)

def parse (m : Nat) (x : Row) (k : Nat) (v : Word) :=
  c.matchesAt x (c.row (due c k v)) (bits c m k v)

theorem low {i j : Nat} (h : i≤j) (v : Word) :
    due c j v%2^(i+1)=(bias c i+age j v)%2^(i+1) := by
  obtain ⟨d,r⟩ := coherent c i j h
  rw [due,r,Nat.add_right_comm,
    show 2^(i+2)*d=2^(i+1)*(2*d) by rw [Nat.pow_succ _ (i+1),Nat.mul_assoc],
    Nat.add_mul_mod_self_left]

theorem position {j k m : Nat} {u v : Word}
    (h : due c j u%2^bits c m k v=due c k v%2^bits c m k v) : j=k := by
  have a (i : Nat) (e : i≤j) (f : i≤k) : age j u%2^(i+1)=age k v%2^(i+1) := by
    apply (cancel (r:=bias c i)).mp
    have g : 2^(i+1) ∣ 2^bits c m k v := Nat.pow_dvd_pow _ (by unfold bits;omega)
    rw [←low c e,←low c f,←Nat.mod_mod_of_dvd _ g,h,Nat.mod_mod_of_dvd _ g]
  rcases Nat.le_total j k with l|l
  · have e := (a j (Nat.le_refl _) l).symm
    rw [Queue.Binary.digit] at e
    exact (GuardSentinel.rankFixed e).symm
  have e := a k l (Nat.le_refl _)
  rw [Queue.Binary.digit] at e
  exact GuardSentinel.rankFixed e

theorem parsed {m j : Nat} {u : Word} (h : u.length≤capacity c m j) (k : Nat) (v : Word) :
    parse c m (c.row (due c j u)) k v=true ↔ j=k ∧ v=u := by
  rw [parse,c.residue]
  constructor
  · intro e
    obtain rfl := position c e
    rw [due,due,cancel] at e
    exact (Queue.Binary.compare h).mp e
  rintro ⟨rfl,rfl⟩
  rfl

end Rule30.Copper.GuardBeacon

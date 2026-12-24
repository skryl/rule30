import Rule30.QueueDialRippleCascade

/-! A query moves one cell per ordinary tick until the first station
recognizing two modulo four. The station is unique. Its selection
uses the current pulse and the local history, never an address. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def accepts (x : Row) (s q : Nat) :=
  let f := layer x q
  matchAt q (f (6*s+q)) (history f (6*s+q)).fourth=true

def search (x : Row) (s q : Nat) :=
  accepts x s q ∧ ∀r<q,¬accepts x s r

theorem criterion (s q : Nat) :
    accepts root s q ↔ ∃a,s=2^q*a ∧ a%4=2 := by
  have g := network q
  have criterionAt (a : Nat) (p : 0<a) (e : s=2^q*a) :
      accepts root s q ↔ a%4=2 := by
    dsimp only [accepts]
    rw [show 6*s+q=date q a by unfold date;omega,current g,memory g]
    exact mark q a p
  constructor
  · intro h
    have u := h
    dsimp only [accepts,matchAt] at u
    have v := (of_decide_eq_true u).1
    obtain ⟨a,p,l,_⟩ := (g _ _).mp v
    have e : s=2^q*a := by unfold date at l;omega
    exact ⟨a,e,(criterionAt a p e).mp h⟩
  rintro ⟨a,y,e⟩;exact (criterionAt a (by omega) y).mpr e

theorem earlier (s q r : Nat) (h : accepts root s q) (l : r<q) : ¬accepts root s r := by
  intro f
  obtain ⟨a,e,g⟩ := (criterion s q).mp h
  obtain ⟨b,y,k⟩ := (criterion s r).mp f
  have d : 2^(r+2)∣s := by
    rw [e,show a=2*(a/2) by omega,←Nat.mul_assoc,←Nat.pow_succ]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  obtain ⟨c,z⟩ := d
  rw [y,Nat.pow_add _ r 2,Nat.mul_assoc] at z
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) z
  omega

theorem picked (s q : Nat) (g : accepts root s q) (r : Nat) :
    search root s r ↔ r=q := by
  constructor
  · rintro ⟨y,f⟩
    rcases Nat.lt_trichotomy r q with h|h|h
    · exact False.elim (earlier s q r g h y)
    · exact h
    exact False.elim (f q h g)
  rintro rfl
  exact ⟨g,fun j h => earlier s r j g h⟩

def station (n : Nat) (b : Bool) := 3*n+2*b.toNat

theorem selected (n : Nat) (b : Bool) (v : Word) :
    accepts root (release (3*n) (b::v)) (station n b) := by
  rw [criterion]
  cases b
  · refine ⟨body (false::v)+2,by simp [release,station],?_⟩
    rw [body,Bool.toNat_false];omega
  refine ⟨2*(1+body v),?_,by have := Queue.twice v;omega⟩
  rw [release,body,station,Bool.toNat_true,Nat.mul_one,Nat.pow_add _ (3*n) 2,
    Nat.mul_assoc (2^(3*n))]
  congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple

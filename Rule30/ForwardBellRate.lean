import Rule30.ForwardBellScan

/-!
One last search, starting at twice the end power H,
has exactly 64H east ticks. Discounting only those ticks makes
the total correction independent of every accumulated delay.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Duet (Slot slot cap top)
open ForwardLocal (Home)

def rate (z : Nat) := 128*cap z
def denom (z : Nat) := 64*rate z

variable {p : Target} {z k : Nat}

theorem rate_pos (z : Nat) : 0<rate z :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem room (i : Slot p) (z : Nat) (l b : Bool) :
    3*rate z≤i.speed z l b := by
  have h := Duet.tall z
  have e : cap z≤top z*2 := by
    rw [cap,Duet.height,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have v : charge i.odd i.mark b≤25 := by
    cases i.odd <;> cases i.mark <;> cases b <;> decide
  rw [rate,Duet.Slot.speed]
  split <;> omega

theorem scale (z : Nat) (h : 0<k) :
    2*Heads.edge z k=unit (k-1)*rate z := by
  rw [Heads.edge,Duet.scale _ h,rate,show 128=2*64 from rfl]
  ac_rfl

theorem enough (p : Target) (z : Nat) (h : 0<k) (l b : Bool) :
    3*(2*Heads.edge z k)≤gain p z k l [b] := by
  rw [scale z h,Nat.mul_left_comm,Duet.speed _ _ _ h]
  exact Nat.mul_le_mul_left _ (room ..)

theorem payment (p : Target) (z : Nat) (h : 0<k) (l b : Bool) :
    (slot p k).speed z l b*(32*(2*Heads.edge z k))=rate z*(32*gain p z k l [b]) := by
  rw [scale z h,Duet.speed _ _ _ h]
  ac_rfl

theorem velocity (i : Slot p) (z : Nat) (l b : Bool) (v : Int)
    (h : v=0 ∨ v=rate z ∨ v=(rate z:Int)-i.speed z l b) :
    -↑(denom z)≤v ∧ v≤denom z := by
  have t := (Duet.ratio i z l b).2
  unfold Duet.width at t
  unfold denom
  unfold rate at *
  rcases h with rfl|rfl|rfl <;> omega

theorem motion (z : Nat) (x v : Int) (l : -↑(denom z)≤v) (r : v≤denom z) :
    let d : Int := denom z;
    -1≤(x+v)/d-x/d ∧ (x+v)/d-x/d≤1 ∧ 0≤(x+v)%d ∧ (x+v)%d<d := by
  have p : 0<(denom z:Int) := Int.ofNat_pos.mpr (Nat.mul_pos (by decide : 0<64) (rate_pos z))
  have a := Int.ediv_le_ediv p (show x+ -1*denom z≤x+v by omega)
  have b := Int.ediv_le_ediv p (show x+v≤x+1*denom z by omega)
  rw [Int.add_mul_ediv_right _ _ (by omega)] at a b
  exact ⟨by omega,by omega,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p⟩

theorem origin (z : Nat) (x : Int) :
    x=0 ↔ x/denom z=0 ∧ x%denom z=0 := by
  constructor
  · rintro rfl;simp
  rintro ⟨a,b⟩
  have e := Int.ediv_add_emod x (denom z)
  rw [a,b] at e
  omega

theorem home {t u : Nat} {x v : Int} (p : 0<v) (h : t≤u)
    (f : x+v*((u:Int)-t)=0) : Home v t x u := by
  induction m : u-t generalizing t x with
  | zero =>
    have l : u=t := by omega
    subst u
    simp at f
    subst x
    exact .stop
  | succ m ih =>
    apply Home.tick
    · have := Int.mul_pos p (show 0<(u:Int)-t by omega)
      omega
    apply ih (by omega) _ (by omega)
    rw [show (u:Int)-↑(t+1:Nat)=((u:Int)-t)-1 by omega,Int.mul_sub,Int.mul_one]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Route

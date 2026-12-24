import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMate

/-!
Pack the independent delay paths into one periodic bit stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

def offset (d : Nat) (s : Bool) (h m : Nat) :=
  spread d s h*m+tag s h

def localTag (d r : Nat) := r%tile d%64
def right (d r : Nat) := decide (40≤localTag d r)
def head (d r : Nat) := localTag d r-(if right d r then 40 else 20)
def rank (d r : Nat) := r%tile d/pace d (right d r) (head d r)
def adjust (d r : Nat) :=
  if r%tile d<64 then 0 else offset d (right d r) (head d r) (rank d r)

def index (d r : Nat) :=
  let v := adjust d r
  (r+period d*v-v)/pitch d

variable {d h m : Nat} {s : Bool}

theorem room (a : 0<d) (e : Dwell.lane h) (s : Bool) (b : m<1152*d) :
    pace d s h*m+tag s h<tile d := by
  have t := spacing s e
  have u := Nat.mul_le_mul_right m (rates s e d).2.1
  have z := Nat.mul_le_mul_left (d+1) (Nat.le_of_lt b)
  rw [Nat.mul_left_comm _ 1152,Nat.mul_comm (d+1) d] at z
  have y := Nat.le_mul_of_pos_left (d+1) a
  rw [gear,←Nat.mul_assoc,Nat.mul_assoc (64*42)] at u
  rw [tile,unit,Nat.mul_assoc 50000]
  omega

theorem header (a : 0<d) (b : h<64) (j : Nat) :
    let r := pitch d*j+h
    r%tile d=h ∧ adjust d r=0 ∧ index d r=j := by
  have u := size a
  have e : (pitch d*j+h)%tile d=h := by
    rw [Nat.add_comm,pitch,Nat.mul_comm 42,Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have x : adjust d (pitch d*j+h)=0 := by rw [adjust,e,if_pos b]
  refine ⟨e,x,?_⟩
  dsimp only
  rw [index,x,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.add_comm,
    Nat.add_mul_div_left _ _ u.2.2.1,Nat.div_eq_of_lt (by unfold pitch;omega),Nat.zero_add]

theorem address (a : 0<d) (e : Dwell.lane h) (s : Bool) (v : 0<m) (b : m<1152*d) (j : Nat) :
    let r := pitch d*j+offset d s h m
    64≤r%tile d ∧ right d r=s ∧ head d r=h ∧ rank d r=m := by
  let r := pitch d*j+offset d s h m
  have t := room a e s b
  have w := spacing s e
  have g := (rates s e d).1
  have y := Nat.le_mul_of_pos_right (pace d s h) v
  have z : r%tile d=pace d s h*m+tag s h := by
    have f : r=pace d s h*m+tag s h+tile d*(42*j+width d s*m) := by
      unfold r offset spread weight pitch
      rw [Nat.add_mul,Nat.mul_add (tile d),Nat.mul_left_comm (tile d) 42,Nat.mul_assoc,Nat.mul_assoc]
      omega
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t]
  have p : localTag d r=tag s h := by
    rw [localTag,z,Nat.add_comm,pace,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w.2.2.2]
  have l : right d r=s := by
    rw [right,p]
    cases s <;> simp [tag] <;> omega
  have q : head d r=h := by
    rw [head,l,p]
    cases s <;> simp [tag] <;> omega
  refine ⟨by change 64≤r%tile d;omega,l,q,?_⟩
  change rank d r=m
  rw [rank,l,q,z,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

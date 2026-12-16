import Rule30.DoubleRelayBobbinTrackQuietRelayReport
import Rule30.DoubleRelayBobbinTrackQuietAnchorStationLimit

/-! A date leak specific to the Quiet command clock. For a generated
input symbol the authenticated date and command index determine the
bit, independently of the initial tape, table or retry counts. At
earlier indices the sole extra input is that original tape digit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def predict (k t : Nat) := !(t+2).testBit (k+1)
def initial (k t : Nat) := (2^(k+1)-1-(t+2)%2^(k+1))/2

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k : Nat)

theorem balance :
    Relay.date p w r k+2+2*number w+1 =
      2^(k+1)*(2+number (line p w k)+2*delay r k) := by
  have h : age 0 w+Relay.date p w r k=2^(k+1)*(2+number (line p w k)+2*delay r k) := by
    rw [Relay.date,tick,restored,late,Quiet.date,←Nat.add_assoc,←Nat.add_assoc,
      (aligned p w k).1,Nat.mul_add _ _ (2*delay r k),Nat.pow_succ 2 (k+1),Nat.mul_assoc]
    congr 1
    rw [age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1
    omega
  rw [age,Nat.pow_zero,Nat.one_mul] at h
  omega

private theorem split {x y m u : Nat} (pos : 0<m) (e : x+y+1=m*u) :
    x/m+y/m+1=u ∧ x%m+y%m+1=m := by
  have a := Nat.mod_add_div x m
  have b := Nat.mod_add_div y m
  have c := Nat.mod_lt x pos
  have d := Nat.mod_lt y pos
  have l : x/m+y/m<u := by
    by_cases g : u≤x/m+y/m
    · have v := Nat.mul_le_mul_left m g
      rw [Nat.mul_add] at v
      omega
    omega
  have h : u<x/m+y/m+2 := by
    by_cases g : x/m+y/m+2≤u
    · have v := Nat.mul_le_mul_left m g
      rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add] at v
      omega
    omega
  have g : x/m+y/m+1=u := by omega
  rw [←g,Nat.mul_succ,Nat.mul_add] at e
  omega

theorem parts :
    (Relay.date p w r k+2)/2^(k+1)+number w/2^k=1+number (line p w k)+2*delay r k ∧
    (Relay.date p w r k+2)%2^(k+1)+2*(number w%2^k)+1=2^(k+1) := by
  have h := split (Nat.two_pow_pos _) (balance p w r k)
  rw [show 2*number w/2^(k+1)=number w/2^k by
      rw [Nat.pow_succ',Nat.mul_div_mul_left _ _ (by decide)],
    show 2*number w%2^(k+1)=2*(number w%2^k) by
      rw [Nat.pow_succ',Nat.mul_mod_mul_left]] at h
  omega

private theorem bit (u : Word) : u.headD false=decide (number u%2=1) := by
  cases u with
  | nil => rfl
  | cons b u => cases b <;> simp [number,Bool.toNat]

theorem prediction :
    (line p w k).headD false=(predict k (Relay.date p w r k) ^^ (number w).testBit k) := by
  rw [bit,predict,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod]
  have g := (parts p w r k).1
  generalize (Relay.date p w r k+2)/2^(k+1)=a at *
  generalize number w/2^k=b at *
  by_cases e : a%2=1 <;> by_cases f : b%2=1 <;> simp [e,f] <;> omega

theorem extract : initial k (Relay.date p w r k)=number w%2^k := by
  have h := (parts p w r k).2
  unfold initial
  omega

theorem generated (g : w.length≤k) :
    initial k (Relay.date p w r k)=number w ∧
    predict k (Relay.date p w r k)=(line p w k).headD false := by
  have l := Nat.lt_of_lt_of_le (Anchor.Station.bound w) (Nat.pow_le_pow_right (by decide) g)
  rw [extract,Nat.mod_eq_of_lt l,prediction p w r k,Nat.testBit_lt_two_pow l,Bool.xor_false]
  exact ⟨rfl,rfl⟩

theorem signal_date (g : w.length≤k) :
    signal p w.length (board w) r k=predict k (Relay.date p w r k) := by
  rw [retry_bits,(generated p w r k g).2]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak

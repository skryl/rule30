import Rule30.CouplerStripeSwitchTripleReturn

/-! Only thirteen stationary sites are sampled. The first hit is
already the tick on which the two incoming rails issue a command. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Plan.Packed (pack pack_bit)

def token (n : Nat) := n==6215 || n==3072 || n==3468 || n==618 ||
  n==783 || n==3177 || n==5125 || n==2626

def read (x : Row) (t : Nat) :=
  pack (fun i => Rule30.run x t (-324+↑i)) 13

def hit (x : Row) (t : Nat) := token (read x t)=true

def quiet (t : Nat) := pack (fun i => bit (template (-324+↑i+↑t)) t) 13

def first (x : Row) (t : Nat) := hit x t ∧ ∀u,u<t → ¬hit x u

def phase (d : Bool) : Nat := if d then 4 else 0
def shift (d : Bool) : Nat := if d then 280 else 0
def origin (n : Nat) (d : Bool) := 980*n+shift d
def date (n : Nat) (d : Bool) := origin n d+604

theorem encode {u v : Nat → Bool} (n : Nat) (e : ∀i,i<n → u i=v i) :
    pack u n=pack v n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit,pack_bit]
  by_cases h : i<n
  · rw [e i h]
  rw [decide_eq_false h]
  rfl

theorem periodic (t : Nat) : read background t=quiet (t%980) := by
  apply encode
  intro i _
  have v := evolves t (-324+↑i+↑t)
  rw [ray,Int.add_sub_cancel] at v
  rw [v,template,template,
    show address (-324+↑i+↑t)=address (-324+↑i+↑(t%980:Nat)) by unfold address;omega,
    bit,bit,show t%7=(t%980)%7 by omega]

end Rule30.WriteChain.Switch.Arrival

import Rule30.CouplerStripeSwitchTripleReturn

/-! Only eleven stationary sites are sampled. The first hit is
already the tick on which the two incoming rails issue a command. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Plan.Packed (pack pack_bit)

def token (n : Nat) := n==1313 || n==1588 || n==391 || n==514

def read (x : Row) (t : Nat) :=
  pack (fun i => Rule30.run x t (-327+↑i)) 11

def hit (x : Row) (t : Nat) := token (read x t)=true

def quiet (t : Nat) := pack (fun i => bit (template (-327+↑i+↑t)) t) 11

def first (x : Row) (t : Nat) := hit x t ∧ ∀u,u<t → ¬hit x u

def date (n : Nat) := 980*n+608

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
  have v := evolves t (-327+↑i+↑t)
  rw [ray,Int.add_sub_cancel] at v
  rw [v,template,template,
    show address (-327+↑i+↑t)=address (-327+↑i+↑(t%980:Nat)) by unfold address;omega,
    bit,bit,show t%7=(t%980)%7 by omega]

end Rule30.WriteChain.Switch.Arrival

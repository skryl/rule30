import Rule30.Simulation
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTableShared

/-!
The low part of an encoded nonempty cyclic tag tape is the head
bit and phase, the quotient is the tail. Each finite appendant adds
a fixed integer at a fixed tail length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

def number : List Bool → Nat
  | [] => 1
  | b::w => b.toNat+2*number w

theorem positive (w : List Bool) : 0<number w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [number];omega

theorem bound (w : List Bool) : number w<2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [number,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem empty (w : List Bool) : number w=1 ↔ w=[] := by
  cases w with
  | nil => simp [number]
  | cons b w =>
    have t := positive w
    rw [number]
    simp only [List.cons_ne_nil,iff_false]
    omega

theorem unique (u v : List Bool) : number u=number v ↔ u=v := by
  induction u generalizing v with
  | nil => rw [eq_comm,number,empty,eq_comm]
  | cons b u ih =>
    cases v with
    | nil => exact empty _
    | cons c v =>
      rw [number,number,List.cons.injEq,←ih v]
      cases b <;> cases c <;> simp <;> omega

theorem append (u v : List Bool) :
    number (u++v)=number u + 2^u.length*(number v-1) := by
  induction u with
  | nil =>
    have h := positive v
    simp [number];omega
  | cons b u ih =>
    rw [List.cons_append,number,number,ih,List.length_cons,Nat.pow_succ,
        Nat.mul_comm _ 2,Nat.mul_assoc 2]
    omega

variable {p : CTS.Program}

def degree (p : CTS.Program) := 2*p.size-1
def limit (p : CTS.Program) (l : Nat) := p.size*2^(l+2)
def token (r : Fin p.size) (w : List Bool) := p.size*number w+r.val
def digit (r : Fin p.size) (b : Bool) := p.size*b.toNat+r.val
def slot (p : CTS.Program) (z : Nat) : Fin p.size := ⟨z%p.size,Nat.mod_lt _ p.positive⟩
def rotate (p : CTS.Program) (z : Nat) := ((slot p z).val+1)%p.size
def payment (p : CTS.Program) (l z : Nat) :=
  if z<p.size then 0 else 2^l*(number (p.rules (slot p z))-1)

theorem span_eq (p : CTS.Program) : degree p+1=2*p.size := by
  have t := p.positive
  unfold degree;omega

theorem fits (r : Fin p.size) (b : Bool) (w : List Bool) :
    token (p:=p) r (b::w)≤limit p w.length := by
  have e := Nat.mul_le_mul_left p.size (bound (b::w))
  rw [Nat.mul_succ,List.length_cons] at e
  change p.size*number (b::w)+p.size≤p.size*2^(w.length+2) at e
  unfold token limit
  omega

theorem unpack (r : Fin p.size) (b : Bool) (w : List Bool) :
    token (p:=p) r (b::w)/(degree p+1)=number w ∧
    token (p:=p) r (b::w)%(degree p+1)=digit (p:=p) r b := by
  have t := p.positive
  have e : digit (p:=p) r b<degree p+1 := by
    rw [span_eq]
    cases b <;> simp [digit] <;> omega
  have z : token (p:=p) r (b::w)=digit (p:=p) r b+(degree p+1)*number w := by
    rw [span_eq,token,digit,number,Nat.mul_add,←Nat.mul_assoc p.size,
      Nat.mul_comm p.size 2]
    omega
  rw [z,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt e,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e]
  exact ⟨rfl,rfl⟩

theorem which (r : Fin p.size) (b : Bool) : slot p (digit (p:=p) r b)=r := by
  apply Fin.ext
  change (p.size*b.toNat+r.val)%p.size=r.val
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt r.isLt]

theorem paid (r : Fin p.size) (b : Bool) (w : List Bool) :
    let s : CTS.Config p := ⟨r,b::w⟩
    number w+payment p w.length (digit (p:=p) r b)=number (CTS.next s).tape ∧
      rotate p (digit (p:=p) r b)=(CTS.next s).phase.val := by
  dsimp only [CTS.next]
  rw [rotate,payment,which]
  cases b
  · simp [digit,r.isLt]
  simp [digit,append] <;> omega

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

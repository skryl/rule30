import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnPort

/-!
A weighted first step returns both the new tape and the previous
digit. Their linear combination is the dividend seen by the
periodic stock. No computed phase, length, tape or head is loaded.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {p : CTS.Program} {f : Tape → Tape} {n B : Nat}

def radix (p : CTS.Program) := 2*p.size
def width (p : CTS.Program) := 2*radix p
def scale (p : CTS.Program) (G : Nat) := G*radix p+1

def address (r : Fin p.size) (b : Bool) (w : List Bool) :=
  radix p*number (CTS.next (p:=p) ⟨r,b::w⟩).tape+digit (p:=p) r b
def raw (G : Nat) (r : Fin p.size) (b : Bool) (w : List Bool) :=
  radix p*(scale p G*number w)+digit (p:=p) r b
def bound (p : CTS.Program) (G L : Nat) := radix p*(scale p G*2^(L+1))
def buy (p : CTS.Program) (G L z : Nat) := scale p G*payment p L z+G*z

theorem small (r : Fin p.size) (b : Bool) : digit (p:=p) r b<radix p := by
  cases b <;> simp [digit,radix] <;> omega

theorem divides {z : Nat} (l : z<radix p) (q : Nat) :
    (radix p*q+z)/radix p=q ∧ (radix p*q+z)%radix p=z := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem fits (G : Nat) (r : Fin p.size) (b : Bool) (w : List Bool) :
    raw (p:=p) G r b w≤bound p G w.length := by
  have a := Nat.mul_lt_mul_of_pos_left (Tag.bound w) (show 0<scale p G by unfold scale;omega)
  have u := Nat.mul_le_mul_left (radix p) a
  rw [Nat.mul_succ] at u
  have l := small (p:=p) r b
  rw [raw,bound]
  omega

theorem returned (G : Nat) (r : Fin p.size) (b : Bool) (w : List Bool) :
    let a := raw (p:=p) G r b w
    let d := degree p+1
    let t := address (p:=p) r b w
    a/d+buy p G w.length (a%d)=dividend G (radix p) t := by
  have z := small (p:=p) r b
  have v := divides (p:=p) z (scale p G*number w)
  have q := divides (p:=p) z (number (CTS.next (p:=p) ⟨r,b::w⟩).tape)
  dsimp only [raw,address,dividend]
  rw [show degree p+1=radix p from span_eq _,v.1,v.2,q.1,buy,
    ←Nat.add_assoc,←Nat.mul_add,(Tag.paid (p:=p) r b w).1,
    scale,Nat.add_mul,Nat.one_mul,Nat.mul_add,←Nat.mul_assoc]
  omega

def seedAt (G : Nat) (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Divide.encode (degree p) (bound p G w.length) (raw (p:=p) G r b w)
def bank (p : CTS.Program) (f : Tape → Tape) (n G L : Nat) :=
  Divide.Table.source f n (degree p) (bound p G L) (buy p G L) (fun _ => 0)
def edge (p : CTS.Program) (n G L : Nat) :=
  Divide.Table.last n (degree p) (bound p G L) (buy p G L) (fun _ => 0)
def bias (p : CTS.Program) (B G L : Nat) :=
  Divide.Table.bias B (degree p) (bound p G L) (buy p G L) (fun _ => 0)

theorem delivered (G : Nat) (r : Fin p.size) (b : Bool) (w : List Bool)
    (h : Supports f n B 0 (seedAt (p:=p) G r b w)) :
    Supports (bank p f n G w.length) (edge p n G w.length) (bias p B G w.length)
      (dividend G (radix p) (address (p:=p) r b w)) 0 := by
  have v := Divide.Table.mapped h (fits (p:=p) G r b w) (buy p G w.length) (fun _ => 0)
  dsimp only at v
  rw [Nat.zero_add,returned] at v
  exact v

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

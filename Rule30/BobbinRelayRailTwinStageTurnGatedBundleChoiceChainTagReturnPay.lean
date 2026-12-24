import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnSeed

/-!
Recover the length of the suffix after the second pop from the first
selected digit and the original length. The other bit of the active
slot is the actual new head. This bank contains no tape-dependent
parameters.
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

variable {p : CTS.Program}

def extra (p : CTS.Program) (z : Nat) :=
  if z<p.size then 0 else (p.rules (slot p z)).length
def lengthAt (p : CTS.Program) (L s : Nat) := L+extra p (s%radix p)-1
def digitAt (p : CTS.Program) (s : Nat) :=
  p.size*(s/radix p)+rotate p (s%radix p)

def command (p : CTS.Program) (L s : Nat) :=
  2*payment p (lengthAt p L s) (digitAt p s)+1-s/radix p

def capacity (g : Bank) : Nat → Nat
  | 0 => 1
  | s+1 => max (g s+1) (capacity g s)

def range (p : CTS.Program) (L : Nat) := capacity (command p L) (width p)
def program (p : CTS.Program) (L : Nat) := punch (range p L) (width p) (command p L)

theorem room (g : Bank) (M : Nat) : ∀s<M,g s<capacity g M := by
  induction M with
  | zero => intro s l;omega
  | succ M ih =>
    intro s l
    rw [capacity]
    by_cases e : s=M
    · subst s;omega
    have q := ih s (by omega)
    omega

theorem legal (p : CTS.Program) (L : Nat) : ∀s<width p,command p L s<range p L :=
  room _ _

theorem wide (p : CTS.Program) : 0<width p := by
  have e := p.positive
  unfold width radix;omega

theorem positive (p : CTS.Program) (L : Nat) : 0<range p L :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (legal p L 0 (wide p))

theorem grew (r : Fin p.size) (b : Bool) (w : List Bool) :
    (CTS.next (p:=p) ⟨r,b::w⟩).tape.length=w.length+extra p (digit (p:=p) r b) := by
  rw [extra,which]
  cases b <;> simp [digit,CTS.next,r.isLt,show ¬p.size+r.val<p.size by omega]

theorem locate (r : Fin p.size) (b : Bool) (w : List Bool) (c : Bool) (v : List Bool)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) :
    let t := address (p:=p) r b w
    let z := digit (p:=p) r b
    t/width p=number v ∧ t%width p=radix p*c.toNat+z := by
  have a := small (p:=p) r b
  have l : radix p*c.toNat+digit (p:=p) r b<width p := by
    cases c <;> simp [width] <;> omega
  have y : address (p:=p) r b w=radix p*c.toNat+digit (p:=p) r b+width p*number v := by
    rw [address,e,number,width,Nat.mul_add,←Nat.mul_assoc (radix p),Nat.mul_comm (radix p) 2]
    omega
  dsimp only
  rw [y,Nat.add_mul_div_left _ _ (wide p),Nat.div_eq_of_lt l,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem selected (r : Fin p.size) (b : Bool) (w : List Bool) (c : Bool) (v : List Bool)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) :
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let t := address (p:=p) r b w
    let s := t%width p
    lengthAt p w.length s=v.length ∧ digitAt p s=digit (p:=p) y.phase c ∧
      t/radix p+command p w.length s+1=2*(number (CTS.next y).tape+1) := by
  let y := CTS.next (p:=p) ⟨r,b::w⟩
  let t := address (p:=p) r b w
  let s := t%width p
  have l := small (p:=p) r b
  have h : s/radix p=c.toNat ∧ s%radix p=digit (p:=p) r b := by
    unfold s t
    rw [(locate (p:=p) r b w c v e).2]
    exact divides (p:=p) l _
  have z : lengthAt p w.length s=v.length := by
    have a := grew (p:=p) r b w
    rw [e,List.length_cons] at a
    rw [lengthAt,h.2];omega
  have q : digitAt p s=digit (p:=p) y.phase c := by
    rw [digitAt,h.1,h.2,(Tag.paid (p:=p) r b w).2]
    rfl
  have k : t/radix p=c.toNat+2*number v := by
    rw [show t=radix p*number y.tape+digit (p:=p) r b from rfl,
      (divides (p:=p) l _).1,show y.tape=c::v from e,number]
  have a : y=⟨y.phase,c::v⟩ := by
    have b := e
    change y.tape=c::v at b
    rw [←b]
  have v' : number v+payment p v.length (digit (p:=p) y.phase c)=
      number (CTS.next y).tape := by
    conv => rhs; rw [a]
    exact (Tag.paid (p:=p) y.phase c v).1
  refine ⟨z,q,?_⟩
  change t/radix p+command p w.length s+1=2*(number (CTS.next y).tape+1)
  rw [k,command,z,q,h.1,←v']
  cases c <;> simp <;> omega

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

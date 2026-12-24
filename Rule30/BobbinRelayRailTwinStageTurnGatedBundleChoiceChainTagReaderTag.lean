import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReaderStep

/-!
The first step returns the complete complemented tape in the front
and the next appendant code in the rear. Its sign drives the plate.
The selector bank takes the input length, never a predicted new one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

variable {p : CTS.Program} {f : Tape → Tape} {n B : Nat}

def inv (w : List Bool) := w.map (!·)
def code (w : List Bool) := number (inv w)
def flipped (p : CTS.Program) : CTS.Program :=
  ⟨p.size,p.positive,fun r => inv (p.rules r)⟩

def payload (p : CTS.Program) (r : Fin p.size) := code (p.rules r)-1
def nextBank (p : CTS.Program) (z : Nat) :=
  payload p ⟨rotate p z,Nat.mod_lt _ p.positive⟩
def add (p : CTS.Program) := payment (flipped p)

theorem nil (w : List Bool) : code w=1 ↔ w=[] := by
  simp [code,empty,inv]

theorem inj (u v : List Bool) : code u=code v ↔ u=v := by
  rw [code,code,unique]
  constructor
  · intro h
    simpa [inv,Function.comp_def] using congrArg inv h
  exact fun h => h ▸ rfl

theorem sign (p : CTS.Program) (r : Fin p.size) :
    payload p r=0 ↔ p.rules r=[] := by
  have t : 0<code (p.rules r) := positive _
  rw [←nil,payload]
  omega

theorem unpacked (r : Fin p.size) (b : Bool) (w : List Bool) :
    let t := CTS.next (p:=p) ⟨r,b::w⟩
    number (inv w)+add p (inv w).length (digit (p:=p) r b)=code t.tape ∧
    nextBank p (digit (p:=p) r b)=payload p t.phase := by
  dsimp only [CTS.next]
  have h := (paid (p:=flipped p) r b (inv w)).1
  refine ⟨?_,?_⟩
  · change number (inv w)+add p (inv w).length (digit (p:=p) r b)=_ at h
    rw [h]
    cases b <;> simp [CTS.next,flipped,inv,code]
  unfold nextBank
  apply congrArg (payload p)
  apply Fin.ext
  change rotate p (digit (p:=p) r b)=(r.val+1)%p.size
  rw [rotate,which]

def bank (p : CTS.Program) (f : Tape → Tape) (n l : Nat) :=
  Divide.Table.source f n (degree p) (limit p l) (add p l) (nextBank p)
def edge (p : CTS.Program) (n l : Nat) :=
  Divide.Table.last n (degree p) (limit p l) (add p l) (nextBank p)
def bias (p : CTS.Program) (B l : Nat) :=
  Divide.Table.bias B (degree p) (limit p l) (add p l) (nextBank p)
def physical (p : CTS.Program) (f : Tape → Tape) (n B l : Nat) :=
  row (bank p f n l) (edge p n l) (bias p B l)

theorem computed (r : Fin p.size) (b : Bool) (w : List Bool)
    (h : Supports f n B 0 (seedRear (p:=p) r b (inv w))) :
    let t := CTS.next (p:=p) ⟨r,b::w⟩
    Supports (bank p f n w.length) (edge p n w.length) (bias p B w.length)
      (code t.tape) (payload p t.phase) := by
  have v := Divide.Table.mapped h (fits (p:=p) r b (inv w))
    (add p (inv w).length) (nextBank p)
  obtain ⟨a,c⟩ := unpack (p:=p) r b (inv w)
  obtain ⟨e,u⟩ := unpacked (p:=p) r b w
  dsimp only at v
  rw [Nat.zero_add,a,c,e,u,show (inv w).length=w.length by simp [inv]] at v
  exact v

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

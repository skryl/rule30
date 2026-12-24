import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTag

/-!
A nonempty cyclic tag configuration takes one step. The resulting
queue code is unary in the front, the next phase is in the rear,
and one cell reports emptiness of the output tape.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

variable {p : CTS.Program}

def extent (p : CTS.Program) (l : Nat) := limit p l+degree p
def seedRear (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Divide.encode (degree p) (limit p w.length) (token (p:=p) r (b::w))
def baseAt (p : CTS.Program) (l : Nat) :=
  Divide.Table.bias (Reread.bias (extent p l)) (degree p) (limit p l)
    (payment p l) (rotate p)
def input (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Reread.exactTape (extent p w.length) 0 (seedRear (p:=p) r b w)
def sizeAt (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Reread.sizeAt (extent p w.length) 0 (seedRear (p:=p) r b w)

def start (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Divide.Table.source (input (p:=p) r b w) (sizeAt (p:=p) r b w)
    (degree p) (limit p w.length) (payment p w.length) (rotate p)
def edgeAt (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Divide.Table.last (sizeAt (p:=p) r b w) (degree p) (limit p w.length)
    (payment p w.length) (rotate p)

theorem load (r : Fin p.size) (b : Bool) (w : List Bool) :
    Supports (input (p:=p) r b w) (sizeAt (p:=p) r b w) (Reread.bias (extent p w.length))
      0 (seedRear (p:=p) r b w) := by
  apply Chain.square (Nat.zero_le _)
  unfold seedRear Divide.encode extent
  omega

/-- The output tape code and output phase occupy the front and rear
of the same pair, with an arbitrary common unused continuation. -/
theorem command (r : Fin p.size) (b : Bool) (w : List Bool) :
    let s : CTS.Config p := ⟨r,b::w⟩
    Supports (start (p:=p) r b w) (edgeAt (p:=p) r b w) (baseAt p w.length)
      (number (CTS.next s).tape) (CTS.next s).phase.val := by
  have t := Divide.Table.mapped (load (p:=p) r b w) (fits (p:=p) r b w)
    (payment p w.length) (rotate p)
  obtain ⟨a,c⟩ := unpack (p:=p) r b w
  obtain ⟨e,u⟩ := paid (p:=p) r b w
  dsimp only at t
  rw [Nat.zero_add,a,c,e,u] at t
  exact t

def initial (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Divide.Table.showAt (start (p:=p) r b w) (edgeAt (p:=p) r b w) (p.size-1)

def bit (x : Row) (p : CTS.Program) (l q : Nat) :=
  Divide.Table.mark x (baseAt p l) (p.size-1) q
def phaseBit (x : Row) (p : CTS.Program) (q : Nat) :=
  Divide.pin x (p.size-1) (p.size-1-q)

theorem observations (r : Fin p.size) (b : Bool) (w : List Bool) :
    let s : CTS.Config p := ⟨r,b::w⟩
    let x := initial (p:=p) r b w
    (∀q≤number (CTS.next s).tape,bit x p w.length q=(q != number (CTS.next s).tape)) ∧
    (∀q<p.size,phaseBit x p q=true ↔ (CTS.next s).phase.val=q) := by
  have h := Divide.Table.shared (command (p:=p) r b w) (p.size-1)
  exact ⟨h.2.2.1,fun _ l => h.2.2.2 _ (by omega)⟩

theorem halt (r : Fin p.size) (b : Bool) (w : List Bool) :
    let s : CTS.Config p := ⟨r,b::w⟩
    bit (initial (p:=p) r b w) p w.length 1=false ↔ CTS.halted (CTS.next s) := by
  let s : CTS.Config p := ⟨r,b::w⟩
  have v : 1≤number (CTS.next s).tape := positive _
  have h := (observations (p:=p) r b w).1 1 v
  rw [h]
  simp only [bne_eq_false_iff_eq,CTS.halted,eq_comm (a:=1),empty]

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

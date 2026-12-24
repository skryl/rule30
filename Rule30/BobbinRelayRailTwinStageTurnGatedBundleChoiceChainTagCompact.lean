import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagRun

/-!
A compact loader for the one-symbol direct replay. The two possible
heads share all program parameters, branch lengths and dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

variable {p : CTS.Program}

/-- One-symbol examples. For a fixed phase, changing the head
only changes the branch bit of the initial generator. -/
def trim (r : Fin p.size) := 19*p.size+11+r.val
def leanInput (r : Fin p.size) (b : Bool) :=
  Reread.tape false (!b) p.size 0 (trim (p:=p) r)
def smallBias (r : Fin p.size) := 151*p.size+635+r.val

theorem single (r : Fin p.size) (b : Bool) :
    Supports (leanInput (p:=p) r b) (Reread.depthAt p.size 0)
      (smallBias (p:=p) r) 0 (seedRear (p:=p) r b []) := by
  intro s
  have l : trim (p:=p) r≤Turn.back (!b) p.size 0 := by
    cases b <;> simp [trim,Turn.back,Stage.rate] <;> omega
  have v := Reread.prepared false (!b) p.size 0 (trim (p:=p) r) l s
  have e : Turn.front false p.size 0 + trim (p:=p) r+(3*Turn.speed false+90)=
      smallBias (p:=p) r+0 := by
    simp [Turn.front,Turn.speed,trim,smallBias];omega
  have u : Turn.back (!b) p.size 0-trim (p:=p) r=seedRear (p:=p) r b [] := by
    have g := p.positive
    cases b <;> simp [seedRear,Divide.encode,limit,token,degree,number,
      trim,Turn.back,Stage.rate] <;> omega
  rw [e,u] at v
  exact v

def small (r : Fin p.size) (b : Bool) :=
  let n := Reread.depthAt p.size 0
  let f := Divide.Table.source (leanInput (p:=p) r b) n (degree p) (limit p 0)
    (payment p 0) (rotate p)
  let m := Divide.Table.last n (degree p) (limit p 0) (payment p 0) (rotate p)
  Divide.Table.showAt f m (p.size-1)

def offset (r : Fin p.size) :=
  Divide.Table.bias (smallBias (p:=p) r) (degree p) (limit p 0) (payment p 0) (rotate p)

theorem compact (r : Fin p.size) (b : Bool) :
    let s : CTS.Config p := ⟨r,[b]⟩
    let x := small (p:=p) r b
    let sample := Divide.Table.mark x (offset (p:=p) r) (p.size-1)
    (∀q≤number (CTS.next s).tape,sample q=(q != number (CTS.next s).tape)) ∧
    (∀q<p.size,phaseBit x p q=true ↔ (CTS.next s).phase.val=q) ∧
    (sample 1=false ↔ CTS.halted (CTS.next s)) := by
  have t := Divide.Table.mapped (single (p:=p) r b) (fits (p:=p) r b [])
    (payment p 0) (rotate p)
  obtain ⟨a,c⟩ := unpack (p:=p) r b []
  obtain ⟨e,u⟩ := paid (p:=p) r b []
  rw [List.length_nil] at e
  dsimp only at t
  rw [Nat.zero_add,a,c,e,u] at t
  have h := Divide.Table.shared t (p.size-1)
  refine ⟨h.2.2.1,fun _ l => h.2.2.2 _ (by omega),?_⟩
  have v := h.2.2.1 1 (positive _)
  change Divide.Table.mark (small (p:=p) r b) (offset (p:=p) r) (p.size-1) 1=_ at v
  rw [v]
  simp only [bne_eq_false_iff_eq,CTS.halted,eq_comm (a:=1),empty]

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

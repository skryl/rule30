import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnSwitch

/-!
Sixteen leading bits of the ancestral word identify the rear marker and receiver
phase. Equality of full words then gives a common depth and eastern prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def branch (j : Nat) := j != 0
def mode (j : Nat) := odd (rearCount j)
def ancestor (N i j : Nat) (c : Bool) :=
  original (data N i j c) (rearCount j) (branch j) c

theorem distinct (a b p y z q : Bool) :
    (∀i : Fin 16, pastBit (entry a b p) i.val=pastBit (entry y z q) i.val) →
      a=y ∧ b=z ∧ p=q := by
  cases a <;> cases b <;> cases p <;> cases y <;> cases z <;> cases q <;> decide +kernel

variable {N M i j r s : Nat} {c f : Bool}

structure Index (w : Text) (n : Nat) (a b p : Bool) (x : Tape) : Prop where
  shape : w=block x (n+1315+(entry a b p).ray+1)
  stored : drop x (n+1315)=tape (entry a b p)

variable {x y : Tape} {n m : Nat} {a b p g l q : Bool} {w : Text}

theorem visible (h : Index w n a b p x) (z : Fin 16) :
    WriteChain.Strip.atBit w z.val=pastBit (entry a b p) z.val := by
  have v := (limits a b p).2.2.1
  rw [h.shape]
  exact head h.stored z.val (by omega)

theorem common (h : Index w n a b p x) (t : Index w m g l q y) :
    a=g ∧ b=l ∧ p=q ∧ n=m ∧ ∀z<n,x z=y z := by
  obtain ⟨eq1,eq2,eq3⟩ := distinct a b p g l q (fun z =>
    (visible h z).symm.trans (visible t z))
  subst g
  subst l
  subst q
  have e := h.shape.symm.trans t.shape
  have d := congrArg List.length e
  rw [length,length] at d
  have u : n=m := by omega
  subst m
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro z f
  let r := n+1315+(entry a b p).ray+1
  have v : z<r := by unfold r;omega
  have h := bit x r (r-1-z) (by omega)
  change block x r=block y r at e
  rw [e,bit y r _ (by omega),show r-1-(r-1-z)=z by omega] at h
  exact h.symm

theorem keyed (u : i≤N) (v : j≤N) (c : Bool) :
    Index (base N i j c) (depth N i j) (branch j) c (mode j) (ancestor N i j c) := by
  obtain ⟨a,d⟩ := (ready u v c).across
  exact ⟨rfl,Recovery.rear a.backward d⟩

theorem compare (u : i≤N) (v : j≤N) (a : r≤M) (b : s≤M)
    (h : base N i j c=base M r s f) :
    branch j=branch s ∧ c=f ∧ mode j=mode s ∧
    depth N i j=depth M r s ∧
    ∀z<depth N i j,ancestor N i j c z=ancestor M r s f z := by
  have e := keyed u v c
  rw [h] at e
  exact common e (keyed a b f)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery

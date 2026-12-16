import Rule30.CyclicScanBobbinSyncPlan
import Rule30.CyclicScanBobbinCircuitLiteral

/-! A synchronized module consists of a binary input board and one natural charge fixed by the layout. Side-by-side composition adds charges. No input assignment is needed to compute the command date. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

structure Module (ι : Type) where
  pins : Board ι
  charge : Nat

variable {ι : Type} {n : Nat} {x y : Module ι} {a b : (ι → Bool) → Tape}

def Good (n : Nat) (x : Module ι) (a : (ι → Bool) → Tape) : Prop :=
  ∀σ, Runs n (values σ x.pins) (a σ) ∧ paid n (values σ x.pins)=x.charge

def couple (x y : Module ι) : Module ι := ⟨x.pins++y.pins,x.charge+y.charge⟩

theorem Good.couple (h : Good n x a) (k : Good n y b) :
    Good n (Sync.couple x y) (fun σ => a σ++b σ) := by
  intro σ
  unfold Sync.couple
  dsimp only
  rw [values.append,(h σ).1.costAppend (k σ).1,(h σ).2,(k σ).2]
  exact ⟨(h σ).1.append (k σ).1,rfl⟩

def extra (x : Module ι) (t : Nat) : Module ι := ⟨x.pins,x.charge+t⟩

theorem Good.continue (h : Good n x a) (k t : Nat)
    (p : ∀σ,Runs k (a σ) (b σ) ∧ paid k (a σ)=t) :
    Good (n+k) (extra x t) b := by
  intro σ
  refine ⟨(h σ).1.chain (p σ).1,?_⟩
  change paid (n+k) (values σ x.pins)=x.charge+t
  rw [(h σ).1.costChain,(h σ).2,(p σ).2]

def staticRow (n : Nat) (u : Tape) : Module ι := ⟨fixed n u,paid n (lift n u)⟩

theorem constant (n : Nat) (u : Tape) : Good (ι:=ι) n (staticRow n u) (fun _ => u) := by
  intro σ
  refine ⟨fixed.produces σ n u,?_⟩
  change paid n (values σ (fixed n u))=paid n (lift n u)
  rw [fixed,onWire.read,Input.read,if_pos rfl]

def splice (n : Nat) (x y : Module ι) : Slot → Module ι
  | .first => x
  | .second => y
  | .fixed r => staticRow n [r]

def join (n : Nat) (x y : Module ι) : List Slot → Module ι
  | [] => staticRow n []
  | p::ps => couple (splice n x y p) (join n x y ps)

theorem connected (h : Good n x a) (k : Good n y b) (ps : List Slot) :
    Good n (join n x y ps) (fun σ => ps.flatMap (Slot.emit (a σ) (b σ))) := by
  induction ps with
  | nil => exact constant _ _
  | cons p ps ih =>
    have e : Good n (splice n x y p) (fun σ => Slot.emit (a σ) (b σ) p) := by
      cases p with
      | first => exact h
      | second => exact k
      | fixed r => exact constant _ _
    exact e.couple ih

def gate (n : Nat) (g : Gate) (x y : Module ι) : Module ι := extra (join n x y (plan g)) (price g)

theorem transformed {u v : (ι → Bool) → Bool}
    (h : Good n x (fun σ => pulse (u σ))) (k : Good n y (fun σ => pulse (v σ))) (g : Gate) :
    Good (n+4) (gate n g x y) (fun σ => pulse (g.result (u σ) (v σ))) :=
  (connected h k (plan g)).continue 4 (price g) (fun σ => fires g (u σ) (v σ))

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync

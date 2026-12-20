import Rule30.GridRevisitMajorityLookupPopulation

/-!
A data-independent list of commands and literal references. Counter credit is measured in whole pulses, ignoring the low bit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

inductive Wire
  | fixed (b : Bool)
  | pin (site : Nat)
  deriving DecidableEq, Repr

def Wire.read (u : Input) : Wire → Bool
  | .fixed b => b
  | .pin r => u r

abbrev Program := List (Op × Wire)
def ops (l : Program) := l.map Prod.fst
def sourceWire (l : Program) (i : Nat) : Wire :=
  match l[i]? with
  | some (_,w) => w
  | none => .fixed false

def supply (l : Program) (u : Input) (i : Nat) := (sourceWire l i).read u

def Goes (u : Input) : Program → Nat → Nat → Prop
  | [],k,j => k=j
  | (o,w)::l,k,j => o.law (w.read u) k ∧ Goes u l (o.next (w.read u) k) j

variable {r l y : Program} {f : Wire}

theorem opLength (l : Program) : (ops l).length=l.length := by simp [ops]

theorem Goes.append (h : Goes u l i j) (g : Goes u r j k) : Goes u (l++r) i k := by
  induction l generalizing i with
  | nil => change i=j at h;subst i;exact g
  | cons a l t =>
    obtain ⟨o,f⟩ := a
    exact ⟨h.1,t h.2⟩

theorem Goes.valid (h : Goes u l i j) (r : Program) :
    Safe (ops l) (supply (l++r) u) i ∧ value (ops l) (supply (l++r) u) i=j := by
  induction l generalizing i with
  | nil => exact ⟨trivial,h⟩
  | cons a l t =>
    obtain ⟨o,f⟩ := a
    have g := t h.2
    exact ⟨⟨h.1,g.1⟩,g.2⟩

def Credit (l : Program) (u : Input) (c : Nat) :=
  ∀i, ∃j, Goes u l i j ∧ j/2=i/2+c

theorem Credit.nil (u : Input) : Credit [] u 0 := fun i=>⟨i,rfl,rfl⟩

theorem Credit.append (h : Credit l u i) (g : Credit r u j) : Credit (l++r) u (i+j) := by
  intro a
  obtain ⟨b,t,y⟩ := h a
  obtain ⟨c,s,z⟩ := g b
  exact ⟨c,t.append s,by omega⟩

def entry (n : Nat) : Program := [(set,.pin n),(join,.pin (n+1)),
  (Signed.add,.fixed true),(subtract,.fixed true)]

theorem one (u : Input) (n k : Nat) :
    Goes u [(set,.pin n)] k (number (k/2) (u n)) :=
  ⟨trivial,(laws _ _).1⟩

theorem two (u : Input) (n i : Nat) :
    Goes u [(join,.pin (n+1))] (number i (u n)) (number i (u n || u (n+1))) := by
  refine ⟨trivial,?_⟩
  change join.next (u (n+1)) _=_
  rw [(laws _ _).2,lowBit,show number i (u n)/2=i by
    unfold number;cases u n <;> simp <;> omega]
  rfl

theorem up (u : Input) (k : Nat) : Goes u [(Signed.add,.fixed true)] k (k+1) :=
  ⟨by simp [Signed.add,arithmetic,legal],(operations true k).1⟩

theorem down (u : Input) (k : Nat) : Goes u [(subtract,.fixed true)] (k+1) k := by
  refine ⟨(operations true (k+1)).2.2.1.mpr (by simp),?_⟩
  exact ((operations true (k+1)).2.1).trans (Nat.add_sub_cancel k 1)

theorem leaf (u : Input) (n : Nat) : Credit (entry n) u 0 := by
  intro k
  have h := ((one u n k).append (two u n _)).append (up u _)
  exact ⟨_,h.append (down u _),by unfold number; cases u n || u (n+1) <;> simp <;> omega⟩

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority

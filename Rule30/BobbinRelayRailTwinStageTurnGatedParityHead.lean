import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnPhysical

/-!
A finite code at the first broken pair records both gate inputs and both outputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The first broken 01 pair, in the absolute checkerboard phase. -/
def Edge (y : Row) (z : Int) :=
  z%2=1 ∧ Calm y z ∧ ¬(y z=false ∧ y (z+1)=true)

def span (p : Bool) := if p then 14 else 7
def code (p c : Bool) :=
  if p then (if c then 0x444 else 0x3444) else (if c then 0x6b else 0x13)

def Packet (y : Row) (z : Int) (p c : Bool) :=
  Edge y z ∧ ∀i : Nat,i<span p → y (z+↑i)=(code p c).testBit i

def Alert (y : Row) := ∃z p c,Packet y z p c

def First (x : Row) (t : Nat) (z : Int) (p c : Bool) :=
  Packet (Rule30.run x t) z p c ∧ ∀r<t,¬Alert (Rule30.run x r)

variable {y : Row} {z w : Int} {p c b f : Bool}

theorem noGap (h : Edge y z) (k : Edge y w) : w≤z := by
  obtain ⟨a,_,d⟩ := h
  obtain ⟨b,v,_⟩ := k
  apply Int.le_of_not_gt
  intro l
  apply d
  rw [v _ (by omega),v _ (by omega),a,show (z+1)%2=0 by omega]
  exact ⟨rfl,rfl⟩

theorem fixed (h : Edge y z) (k : Edge y w) : z=w :=
  Int.le_antisymm (noGap k h) (noGap h k)

theorem disjoint (p c b f : Bool) (h : p≠b ∨ c≠f) :
    ∃i : Fin (min (span p) (span b)),(code p c).testBit i.val≠(code b f).testBit i.val := by
  cases p <;> cases c <;> cases b <;> cases f <;> first
    | exact ⟨⟨0,by decide⟩,by decide⟩
    | exact ⟨⟨3,by decide⟩,by decide⟩
    | exact ⟨⟨12,by decide⟩,by decide⟩
    | simp at h

theorem identified (h : Packet y z p c) (k : Packet y w b f) :
    z=w ∧ p=b ∧ c=f := by
  have eq := fixed h.1 k.1
  subst w
  by_cases a : p≠b ∨ c≠f
  · obtain ⟨i,v⟩ := disjoint p c b f a
    obtain ⟨u,l⟩ := Nat.lt_min.mp i.isLt
    exact False.elim (v ((h.2 _ u).symm.trans (k.2 _ l)))
  exact ⟨rfl,by simp at a;exact a⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head

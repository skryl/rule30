import Rule30.TrackSpoolSpindlePortalCadenceClock

/-!
The unmodified orbit supplies every input row. Each instruction
reads its neighbors, evaluates a gate, leaves the result available
at the following instruction and flips the generated mode.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

variable {x : Row} {j : Int} {s : State} {k n : Nat}

theorem Holds.read (h : Holds x j s) :
    x (j-37)=s.useOr ∧ x (j-41)=s.a ∧ x (j-42)=s.b ∧
    x (j-43)=s.c ∧ x (j-44)=s.d := by
  obtain ⟨a,b,c,d,e,_⟩ := table s
  exact ⟨(h 37 (by decide)).trans a,(h 41 (by decide)).trans b,
    (h 42 (by decide)).trans c,(h 43 (by decide)).trans d,
    (h 44 (by decide)).trans e⟩

theorem Drives.split (g : Drives x j pulse.reverse) :
    Drives x j early.reverse ∧ Drives (Ruler.frame x 3) j late.reverse :=
  Drives.drop (u:=early.reverse) (v:=late.reverse) g

theorem Holds.early (h : Holds x j s) (g : Drives x j pulse.reverse) :
    Store (Ruler.frame x 3) j (after s) := by
  have z := Store.sweep h g.split.1
  rw [List.reverse_reverse] at z
  exact z

theorem Holds.advance (h : Holds x j s) (g : Drives x j pulse.reverse) :
    Holds (Ruler.frame x 15) j (next s) := by
  have z := Store.sweep h g
  rw [List.reverse_reverse] at z
  exact z.width (table s).2.2.2.2.2.2.1

theorem Holds.value (h : Holds x j s) (g : Drives x j pulse.reverse) :
    Ruler.frame x 3 (j-43)=result s :=
  (h.early g 43 (by decide)).trans (table s).2.2.2.2.2.1

theorem Holds.later (h : Holds x j s) (g : Beats x j n) (u : k≤n) :
    Holds (Ruler.frame x (15*k)) j (states s k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,states]
    exact (ih (by omega)).advance (g k u)

theorem Holds.step (h : Holds x j s) (g : Beats x j n) (u : k<n) :
    let z := states s k
    let y := Ruler.frame x (15*k)
    let v := Ruler.frame x (15*k+3) (j-43)
    let t := Ruler.frame x (15*(k+1))
    y (j-37)=z.useOr ∧ y (j-41)=z.a ∧ y (j-42)=z.b ∧
    y (j-43)=z.c ∧ y (j-44)=z.d ∧
    v=result z ∧ t (j-37)=(!z.useOr) ∧ t (j-41)=(next z).a ∧
    t (j-42)=(next z).b ∧ t (j-43)=v ∧ t (j-44)=side z := by
  have a := h.later g (Nat.le_of_lt u)
  obtain ⟨d,e,f,b,c⟩ := a.read
  have v := a.value (g k u)
  have r := (a.advance (g k u)).read
  dsimp only
  rw [Nat.mul_succ,Ruler.add x (15*k) 15,Ruler.add x (15*k) 3,v]
  exact ⟨d,e,f,b,c,rfl,r⟩

theorem Holds.physical (h : Holds x j s) (g : Beats x j n) (u : k<n) :
    Rule30.run x (15*k+3) (j-43+↑(15*k+3:Nat))=result (states s k) ∧
    Rule30.run x (15*(k+1)) (j-43+↑(15*(k+1):Nat))=result (states s k) := by
  have v := (h.later g (Nat.le_of_lt u)).value (g k u)
  rw [←Ruler.add] at v
  exact ⟨v,(h.later g (show k+1≤n from u)).read.2.2.2.1⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

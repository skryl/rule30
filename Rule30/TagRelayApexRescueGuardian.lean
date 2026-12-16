import Rule30.TagRelayApexRescueLoop
import Rule30.TagRelayApexGuardianReceive

/-! Guardian admits unconditional reception at the two-site aperture,
including the branch where all information at the primary site was
lost. The primary detector alone remains silent on those visits. -/
namespace Rule30.TagRelay.Apex.Guardian
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Siren (flag)
open Siren (position)

def loop : Sustain.Loop := ⟨Land.finish,spins,by decide,rfl⟩

variable {i : Nibble} {x : Row}

theorem same_trial (x : Row) (e : Faults) : loop.trial x e=trial x e := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change clear (atTick e (t+1)) (Rule30.step (loop.trial x e t))=_
    rw [ih]
    rfl

theorem follows (h : i∈Siren.Source.seeds) (n : Nat) :
    loop.position (code i) n=code (position i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change move (loop.position (code i) n)=_
    rw [ih,Siren.next]
    have a := (codes _ .pass (Siren.Source.invariant h n).label).2.2
    simpa [arriving] using a

theorem rescued (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (t : Nat) :
    Rescue.signal 5 (trial x e) t ↔
      ∃n,t=visit*n ∧ (Siren.Source.current i n).tape.take 4=flag := by
  have q (n : Nat) := (codes _ .pass (Siren.Source.invariant h n).label).1
  have z := loop.rescued (i:=code i) (x:=x) g e t
  simp only [same_trial,follows h,q] at z
  simp only [Siren.flag_iff h]
  exact z

theorem diagnosed (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (t : Nat)
    (b : Mode) :
    Rescue.classify 5 (trial x e) t b ↔
      ∃n,t=visit*n ∧ (Siren.Source.current i n).tape.take 4=flag ∧ e n=b := by
  have q (n : Nat) := (codes _ .pass (Siren.Source.invariant h n).label).1
  have z := loop.diagnosed (i:=code i) (x:=x) g e t b
  simp only [same_trial,follows h,q] at z
  simp only [Siren.flag_iff h]
  exact z

theorem every_loss (g : Prepared x Siren.start) (t : Nat) :
    (∀dense,¬Loss.Detect.report 8 dense (trial x (fun _ => .blank)) t) ∧
    (Rescue.signal 5 (trial x (fun _ => .blank)) t ↔ ∃n,t=visit*n ∧ 3≤n) := by
  have h : Siren.start∈Siren.Source.seeds := by decide
  constructor
  · intro dense
    rw [delivery g]
    simp
  rw [rescued g h]
  simp only [Siren.flag_iff h,Siren.onset]

theorem reliable :
    ∃a : Encoding, ∀i : Nibble,i∈Siren.Source.seeds →
      ∀(e : Faults) (t : Nat),let v := trial (a.row (Siren.Source.input i)) e
      (Rescue.signal 5 v t ↔ ∃n,t=visit*n ∧ (Siren.Source.current i n).tape.take 4=flag) ∧
      (∀b,Rescue.classify 5 v t b ↔
        ∃n,t=visit*n ∧ (Siren.Source.current i n).tape.take 4=flag ∧ e n=b) := by
  obtain ⟨a,k⟩ := encoding
  exact ⟨a,fun i h e t => ⟨rescued (k i h) h e t,diagnosed (k i h) h e t⟩⟩

end Rule30.TagRelay.Apex.Guardian

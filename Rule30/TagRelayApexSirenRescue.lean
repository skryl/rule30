import Rule30.TagRelayApexLossDetect
import Rule30.TagRelayApexSirenDelivery

/-! A parallel station distinguishes the exact in-flight fault from the
quiet controls. Every genuine transmission produces one report even
when every flag suffers the fault. -/
namespace Rule30.TagRelay.Apex.Siren.Drop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Siren (flag)

variable {x : Row} {i : Nibble}

theorem classified (g : Prepared x i) (e : Faults) (dense hit : Bool) (n t : Nat)
    (u : t<visit) :
    Loss.Detect.test 8 dense hit (trial x e) (visit*n+t) ↔
      position i n=5 ∧ e n=hit ∧ t=(if hit then 2104 else 2109) := by
  apply Loss.Detect.exactly (d:=14284) (by decide) (by decide) (by decide) _ _ u
  · exact fun _ l => column g e n l
  intro j l r
  rw [←Nat.mul_succ,before _ _ _ (by omega)]
  have a := (Beacon.frame (boundary g e (n+1)) regular 0).blank
  rw [Stream.clock,run] at a
  exact a j l r

theorem recognized (g : Prepared x i) (e : Faults) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test 8 dense hit (trial x e) t ↔
      ∃n,t=visit*n+(if hit then 2104 else 2109) ∧ position i n=5 ∧ e n=hit := by
  constructor
  · intro h
    have b := Nat.div_add_mod t visit
    have a := (classified g e dense hit (t/visit) (t%visit)
      (Nat.mod_lt _ (by decide))).mp (by rwa [b])
    rw [a.2.2] at b
    exact ⟨_,b.symm,a.1,a.2.1⟩
  rintro ⟨n,rfl,a,b⟩
  exact (classified g e dense hit n _ (by cases hit <;> decide)).mpr ⟨a,b,rfl⟩

theorem rescued (g : Prepared x i) (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 8 dense (trial x e) t ↔ ∃n,t=visit*n+2104 ∧ position i n=5 :=
  Loss.Detect.report_iff (fun n => visit*n) (fun n => position i n=5) e
    (recognized g e dense) t

theorem authenticated (g : Prepared x i) (h : i∈Source.seeds)
    (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 8 dense (trial x e) t ↔
      ∃n,t=visit*n+2104 ∧ (Source.current i n).tape.take 4=flag := by
  rw [rescued g]
  simp only [flag_iff h]

/-- With all packets damaged the original station stays silent but
the new station still reports every source flag and no other event. -/
theorem all_hit (g : Prepared x start) (dense : Bool) (t : Nat) :
    ¬test dense (trial x (fun _ => true)) t ∧
    (Loss.Detect.report 8 dense (trial x (fun _ => true)) t ↔
      ∃n,t=visit*n+2104 ∧ 3≤n) := by
  rw [delivered g,rescued g]
  simp [onset]

/-- The detector is independent of both source and fault schedule. -/
theorem encoding_rescue :
    ∃a : Encoding, ∀i : Nibble,i∈Source.seeds →
      ∀(e : Faults) (dense : Bool) (t : Nat),
        Loss.Detect.report 8 dense (trial (a.row (Source.input i)) e) t ↔
          ∃n,t=visit*n+2104 ∧ (Source.current i n).tape.take 4=flag := by
  obtain ⟨a,h⟩ := encoding
  exact ⟨a,fun i b => authenticated (h i b) b⟩

end Rule30.TagRelay.Apex.Siren.Drop

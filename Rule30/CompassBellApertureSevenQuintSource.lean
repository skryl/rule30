import Rule30.CompassBellApertureSevenQuintWires

/-!
The same generated physical control is an active binary source
instruction. Substituting the other appendant at that single step
forces the independent fifth result when the third input is low.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quint

def source (N : Nat) (g : Gate) (a b z : Bool) :=
  Anchor.begin (initial N g a b z) (size N) (N+2)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def option (v : Bool) : Fin Anchor.table.program.size :=
  ScanHead.address 443 (Scan.binary v false)


theorem options (v : Bool) :
    (option v).val=143+15*v.toNat ∧ (Anchor.table.program.rules (option v)).length=3384+846*v.toNat := by
  cases v <;> decide +kernel

def Evidence (s : Row) (c : Anchor.Configuration) (v : Bool) :=
  ∃ j, c.tape.length≤j ∧
    let u := iterateSource CTS.next c j
    let e := Anchor.redirect u (option (!v))
    (∀ i≤j,¬Anchor.table.Mark (iterateSource CTS.next c i)) ∧
    Anchor.Fires 443 (Scan.binary v false) u ∧
    (Anchor.reports e ↔ alarm.eventually s) ∧
    (¬alarm.eventually s → Anchor.alive e)

variable {N : Nat}

theorem evidence (u : 24≤N) (g : Gate) (a b z : Bool) :
    Evidence (intervene N (initial N g a b z)) (source N g a b z) (signal a b z) := by
  have p := normal u g a b z
  have e := Anchor.replace (d:=443) (i:=15*N-81) (supported N g a b z)
    (fun i l => p.silent _ (by unfold time;omega)) (by decide) (by omega) (by omega)
  dsimp only at e
  rw [show (↑(15*N-81:Nat):Int)=site N by unfold site;omega,control u] at e
  obtain ⟨j,c,w,t,f,l,q⟩ := e
  have y : iterateSource CTS.next (source N g a b z) j=c := t.arrive 0
  refine ⟨j,w,?_,?_⟩
  · intro i h
    by_cases k : i=j
    · subst i
      rw [y]
      intro m
      have r : option (signal a b z)=Anchor.table.mark := f.1.symm.trans m.1
      have s := congrArg Fin.val r
      rw [(options _).1,show Anchor.table.mark.val=4 by decide +kernel] at s
      omega
    exact t.avoid (by omega)
  rw [y]
  exact ⟨f,l,q⟩

theorem active (u : 24≤N) (g : Gate) (a b z : Bool) :
    (Anchor.reports (source N g a b z) ↔ eval g (label a b z)=true) ∧
    (eval g (label a b z)=false → Anchor.alive (source N g a b z)) := by
  have w := ordinary u g a b z
  refine ⟨(Anchor.exact (supported N g a b z)).symm.trans (Anchor.answer w),?_⟩
  intro h
  rw [h] at w
  exact Anchor.running (supported N g a b z) w

theorem joint (p : Bool → Bool → Bool) (q : Bool) :
    ∃ g : Gate,∀ N≥24,∀ a b z,
      let s := (install N g).row [a,b,z]
      let c := source N g a b z
      let y := if z then q else p a b
      Result s y (time N+44) ∧
      (Anchor.reports c ↔ y=true) ∧ (y=false → Anchor.alive c) ∧
      run s 443 (site N)=signal a b z ∧
      Evidence (intervene N s) c (signal a b z) ∧
      (z=false → Result (intervene N s) q (time N-443+44)) := by
  obtain ⟨g,k,l⟩ := allMaps p q
  refine ⟨g,?_⟩
  intro N u a b z
  rw [wired]
  have e : (if z then q else p a b)=eval g (label a b z) := by
    cases z <;> simp [label,k,l]
  dsimp only
  rw [e]
  exact ⟨ordinary u g a b z,(active u g a b z).1,(active u g a b z).2,control u g a b z,
    evidence u g a b z,by intro h;subst z;rw [←k];exact revised u g a b⟩

end Rule30.Watched.Control.Seven.Edge.Quint

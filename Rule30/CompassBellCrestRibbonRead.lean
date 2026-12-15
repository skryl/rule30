import Rule30.CompassBellCrestRibbonSignal

/-!
Site 12 is high one tick before each contact. At the contact it is
low exactly for a one at the source head, with an exhausted queue
read as zero. The detector watches continuously.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target atStep oneMore)
open Relay (anchor Cell Before Contact waiting listen earlier force)

variable {w : Word} {k : Nat}

theorem ready (w : Word) : Armed (board w) (site 0) :=
  (selected w 0 (Nat.zero_le _) (fun _ l => by omega)).armed

theorem arrived (f : Fault (layout w) k) :
    run (board w) (listen k-1) 12=true ∧ Contact (run (board w) (listen k)) false := by
  have h := called f
  have e := discrepancy f
  by_cases p : 0<k
  · exact h.transmit e p
  have : k=0 := by omega
  subst k
  have s := h.armed.start (h.onset e)
  rw [Wave,show center (anchor 0) 0=9 by decide] at s
  refine ⟨h.result.2.1,s.1,?_⟩
  have t := h.result.2.2
  rw [e] at t
  exact t

theorem checked (e : Before w (3*k+1)) :
    let x := code.row w
    let y := run x (listen k)
    run x (listen k-1) 12=true ∧ Contact y (y 12) ∧
    (y 12=false ↔ target.marked (atStep w (3*k+1))) := by
  dsimp only
  rw [encoded]
  rcases all w with ⟨h,n⟩|⟨i,m,f⟩
  · obtain ⟨u,r⟩ := waiting (ready w) k (fun t _ a => silent n ⟨t,a⟩)
    rw [r.raw]
    exact ⟨u,r,iff_of_false (by decide) (h _)⟩
  have d := earlier e m
  by_cases p : k=i
  · subst i
    obtain ⟨u,r⟩ := arrived f
    rw [r.raw]
    exact ⟨u,r,iff_of_true rfl m.2⟩
  have q := fired f
  obtain ⟨u,r⟩ := waiting (ready w) k
    (fun t l => q.2 t (by unfold listen at l;omega))
  rw [r.raw]
  exact ⟨u,r,iff_of_false (by decide) (m.1 _ (by omega)).2⟩

theorem wire (e : Before w (3*k+1)) :
    let y := run (code.row w) (listen k)
    first (force y false) 18 ∧ ∀ t<29, ¬lit (run (force y true) t) :=
  (checked e).2.1.intervention

theorem readout (e : Before w (3*k+1)) :
    let y := run (code.row w) (listen k)
    first y 18 ↔ target.marked (atStep w (3*k+1)) := by
  obtain ⟨_,h,q⟩ := checked e
  dsimp only at h q ⊢
  rw [←q]
  generalize run (code.row w) (listen k) 12=b at h ⊢
  cases b
  · exact iff_of_true h.lit rfl
  exact iff_of_false (fun f => h.dark _ (by decide) f.1) (by decide)

theorem phaseAt {j : Nat} (h : (atStep w j).tape≠[]) : (atStep w j).phase.val=j%3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : atStep w (j+1)=CTS.next (atStep w j) := by rw [atStep,oneMore];rfl
    rw [e,CTS.next] at h ⊢
    cases g : (atStep w j).tape with
    | nil => rw [g] at h;exact False.elim (h g)
    | cons b v =>
      specialize ih (by rw [g];intro z;cases z)
      change ((atStep w j).phase.val+1)%3=_
      rw [ih];omega

theorem head (e : Before w (3*k+1)) :
    (atStep w (3*k+1)).tape.head?.getD false= !(run (code.row w) (listen k) 12) := by
  have h := (checked e).2.2
  have p : (atStep w (3*k+1)).tape.head?=some true ↔ target.marked (atStep w (3*k+1)) := by
    refine ⟨fun g => ⟨?_,g⟩,And.right⟩
    apply Fin.ext
    change (atStep w _).phase.val=1
    rw [phaseAt (by intro z;rw [z] at g;contradiction)]
    omega
  rw [←p] at h
  generalize (atStep w (3*k+1)).tape.head?=z at *
  generalize run (code.row w) (listen k) 12=b at *
  cases z with
  | none => cases b <;> simp_all
  | some c => cases b <;> cases c <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon

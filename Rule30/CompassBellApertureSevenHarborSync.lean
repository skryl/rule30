import Rule30.CompassBellApertureSevenHarborRun
import Rule30.CompassBellApertureSevenWellEffect

/-!
Harbor and Spring are different preparations. They implement the
same two-state recurrence for the complement command, including
all diagnostic choices. This section transports just that behavior,
and hence the complete mark correspondence, from Well.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Spring (Controls expect swap unedited)
open Well (setup scanner signal play Fires choose)

variable {s : Row} {b : Bool}

def observed (s : Row) (v : Controls) (n : Nat) := probe (block s v n)

theorem Ready.agree (h : Ready s b) (v : Controls) (n : Nat) :
    observed s v n=Well.observed swap b v n := by
  exact ((h.all v n).visit false).1.trans (Spring.observe v swap b n).2.1.symm

theorem Ready.link (h : Ready s b) :
    out s=Spring.out (Spring.initial swap b) := by
  funext n
  exact (h.output n).trans (Spring.ordinary swap b n).2.1.symm

theorem Ready.sync (h : Ready s b) (v : Controls) :
    let σ := setup swap
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
      let y := play σ (Well.signal j v) (Well.initial σ b)
      (∀ n,
        let x := observed s v n
        (Well.tape σ b).length≤j n ∧ Fires σ x (y (j n)) ∧
        y (j n+1)=choose σ x (v n) (y (j n)) ∧
        ∀ k<15,detector.fires (readAt (block s v n) (v n) k) ↔
          k=13 ∧ (scanner σ).Mark (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ observed s v n=true) := by
  obtain ⟨j,g,f,t,q⟩ := Well.sync swap b v
  rw [←show observed s v=Well.observed swap b v from funext (h.agree v)] at t q
  refine ⟨j,g,f,?_,q⟩
  intro n
  obtain ⟨l,a,c,d,e⟩ := t n
  have m : Fires (setup swap) (observed s v n)
      (play (setup swap) (Well.signal j v) (Well.initial (setup swap) b) (j n)) :=
    ⟨Fin.ext (a.trans (Well.portNumber _ _).symm),c,d⟩
  refine ⟨l,m,e,?_⟩
  intro k hk
  have w := (h.all v n).visit (v n)
  rw [w.2.1 _ hk,m.mark]
  exact and_congr Iff.rfl (by rw [observed,w.1])

theorem Ready.ordinary (h : Ready s b) :
    let σ := setup swap
    let y := iterateSource CTS.next (Well.initial σ b)
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
      (∀ n,(Well.tape σ b).length≤j n ∧ Fires σ (out s n) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ detector.fires (run s (due n))) ∧
      (∀ t, detector.fires (run s t) ↔ ∃ n,t=due n ∧ (scanner σ).Mark (y (j n))) := by
  obtain ⟨j,g,f,t,q⟩ := h.sync unedited
  have z : observed s unedited=out s := by
    funext n
    rw [observed,normal,probe,←run_add]
    rfl
  rw [Well.playNext,z] at t q
  refine ⟨j,g,f,fun n => ⟨(t n).1,(t n).2.1⟩,?_,?_⟩
  · intro i
    rw [q]
    apply exists_congr
    intro n
    rw [due,h.window n 13 (by decide)]
    simp
  intro i
  rw [h.every]
  apply exists_congr
  intro n
  rw [(t n).2.1.mark]

end Rule30.Watched.Control.Seven.Edge.Harbor

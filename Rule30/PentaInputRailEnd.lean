import Rule30.PentaInputRoute

/-! The auxiliary circuit for the last transfer needs a finite
moving marker, a passive shift register, and a single OR at site
179. Its initial row is fixed independently of the input. -/
namespace Rule30.Penta.Slant.Difference.Input.Rail
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096

def board (p : Two.CM.Table) (σ : Two.CM.State) (pass : Film) :=
  ring link (sender p σ) pass

theorem fitting : link.phase<link.size := Lab.within _ _

variable (p : Two.CM.Table) (σ : Two.CM.State) (pass : Film)

theorem measured : read link (sender p σ)=Tern.signal p σ := by
  have u := raw p σ
  unfold emitted at u
  unfold read
  exact u

theorem allTaps :
    Taps link (keep (Tern.signal p σ) (read link pass))
      (inject link (sender p σ) pass) := by
  rw [←measured]
  exact tapped _ _ fitting

theorem copy (k : Nat) :
    arrivals (inject link (sender p σ) all) (arrive link k)=Tern.signal p σ k := by
  rw [←measured]
  exact (noLoss _ fitting).finish k

theorem accepted : alarm (board p σ pass) ↔
    ∃k,Tern.signal p σ k=true ∧ pass (link.send k) (link.source k)=true := by
  rw [board,result _ _ fitting,measured]
  rfl

theorem sound (e : alarm (board p σ pass)) : Two.CM.Terminates p σ := by
  obtain ⟨k,b,_⟩ := (accepted p σ pass).mp e
  exact (Tern.universal _ _).mp ⟨k,b⟩

theorem retry (h : Reliable (read link pass)) :
    alarm (board p σ pass) ↔ Two.CM.Terminates p σ := by
  rw [board,result _ _ fitting,measured,←Input.accepted,Input.retry _ _ _ h]

theorem universal :
    alarm (board p σ all) ↔ Two.CM.Terminates p σ :=
  retry _ _ _ ⟨0,fun _ _ => rfl⟩

theorem silent (e : ¬Two.CM.Terminates p σ) (t : Nat) :
    board p σ pass t=ground t := by
  have q := allTaps p σ pass
  exact q.normal (mt q.exact.mpr (mt (sound p σ pass) e)) t

theorem firstReport {k : Nat}
    (h : firstHigh (keep (Tern.signal p σ) (read link pass)) k) :
    firstEnd (board p σ pass) (arrive link k+1224) :=
  (allTaps _ _ _).time h

end Rule30.Penta.Slant.Difference.Input.Rail

import Rule30.PentaTollSwiftRepeatTrace
import Rule30.PentaTollSwiftRepeatSingle

/-! Every starting tick of the one-site monitor, across every
slot boundary. Neither the phase nor the gate is an input to it. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxHeartbeats 3000000

def labels (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (k : Nat) :=
  addr (f (k/2)) p (k/2) (state p d v f (k/2)) (k%2)

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream}

theorem Runs.trace (h : Runs p d v f) : Trace (film p d v f) (labels p d v f) := by
  constructor
  · intro k t l a
    have b := (watch (h.live (k/2))).blank (k%2) l a
    have r : depart (k%2)+t<length := by unfold depart period length;omega
    rw [show depart k+t=length*(k/2)+(depart (k%2)+t) by unfold length depart period;omega,
      atSlot _ _ _ _ _ _ r,safe _ _ _ _ r _ (by decide)]
    exact b
  intro k u l
  have b := (watch (h.live (k/2))).hears (k%2) u l
  have r : anchor (k%2)+u<length := by unfold anchor period length;omega
  rw [show anchor k+u=length*(k/2)+(anchor (k%2)+u) by unfold length anchor period;omega,
    atSlot _ _ _ _ _ _ r,safe _ _ _ _ r _ (by decide)]
  exact b

theorem Runs.agree (h : Runs p d v f) (t : Nat) :
    (∃k,t=anchor k ∧ labels p d v f k=2) ↔ plate.fires (film p d v f t) := by
  rw [h.fires]
  have even (i : Nat) : labels p d v f (2*i)=2 ↔ report p d v f i=true := by
    rw [labels,show 2*i/2=i by omega,show 2*i%2=0 by omega]
    exact (p i).act.mark _
  constructor
  · rintro ⟨k,rfl,b⟩
    obtain ⟨j,rfl|rfl⟩ := halves k
    · exact ⟨j,by unfold anchor period length;omega,(even _).mp b⟩
    rw [labels,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega] at b
    change (p j).dest (state p d v f j)=2 at b
    rw [Rule.dest] at b
    split at b
    · exact False.elim ((show ∀q,Eye.launchState q≠2 by decide) _ b)
    exact False.elim ((show ∀q,Eye.state q false≠2 by decide) _ b)
  rintro ⟨j,rfl,a⟩
  exact ⟨2*j,by unfold anchor period length;omega,(even _).mpr a⟩

theorem Runs.taps (h : Runs p d v f) (t : Nat) :
    sparse (film p d v f) t ↔ plate.fires (film p d v f t) :=
  (h.trace.taps t).trans (h.agree t)

end Rule30.Penta.Toll.Swift.Port

namespace Rule30.Penta.Toll.Swift.Nine.Repeat
set_option Elab.async false
variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem every (t : Nat) :
    sparse (screen (board p σ)) t ↔ plate.fires (screen (board p σ) t) := by
  rw [visible]
  exact (running p σ).taps _

theorem sensor :
    (∃t,sparse (screen (board p σ)) t) ↔ Two.CM.Terminates p σ := by
  simp only [every,universal]

theorem late :
    (∀n,∃t,n≤t ∧ sparse (screen (board p σ)) t) ↔ Two.CM.Terminates p σ := by
  simp only [every,recurrent]

end Rule30.Penta.Toll.Swift.Nine.Repeat

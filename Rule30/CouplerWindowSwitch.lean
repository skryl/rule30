import Rule30.CouplerWindowContrast

/-! Whether the low at site 3 is causal depends on its two
immediate predecessors in space. At a waiting receiver, site 3
can always release the current cycle. During an earlier release
an intervening high can mask that site completely. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry QueueVeto.Contact
namespace Window

variable {x y : Row} {b : Int} {p t : Nat}

def Matches (x y : Row) (b : Int) := ∀ j<b+3, y j=x j

private theorem two (l : Lower x b 9) (a : x (b+1) ≠ x (b+2)) :
    Quiet x b 2 ∧
    (First x b 2 ↔ x (b+2)=true ∨ x (b+3)=false) := by
  have i := l.current
  have now : x b=true := i
  have d : ¬hit x b := fun q => Bool.false_ne_true (q.1.symm.trans now)
  have z : step x (b+1)=false := by
    rw [step,show b+1-1=b by omega,show b+1+1=b+2 by omega,now]
    cases u : x (b+1) <;> cases v : x (b+2) <;> simp [u,v,localRule] at *
  have f : ¬hit (step x) b := fun q => Bool.false_ne_true (z.symm.trans q.2)
  have q : Quiet x b 2 := by
    intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact d
    exact f
  have m : step x b=false := (l.next d).current
  have k : step (step x) b=false := ((l.next d).next f).current
  have r : run x 2 (b+1)=true ↔ x (b+2)=true ∨ x (b+3)=false := by
    change step (step x) (b+1)=true ↔ _
    rw [step,show b+1-1=b by omega,show b+1+1=b+2 by omega,m,z,
      step,show b+2-1=b+1 by omega,show b+2+1=b+3 by omega]
    cases u : x (b+1) <;> cases v : x (b+2) <;> cases w : x (b+3) <;>
      simp [u,v,localRule] at *
  exact ⟨q,fun h => r.mp h.1.2,fun h => ⟨⟨k,r.mpr h⟩,q⟩⟩

theorem Primed.layout (a : Primed x b 9) :
    x (b+1) ≠ x (b+2) ∧ (x (b+2)=true → x (b+3)=false) := by
  have table : ∀ a b c d e : Bool, 16≤depth 9 a b c d e → a ≠ b ∧
      (b=true → c=false) := by decide +kernel
  exact table _ _ _ _ _ a.2

theorem Primed.switch (a : Primed x b 9) (h : Matches x y b) :
    Quiet y b 2 ∧
    (First y b 2 ↔ x (b+2)=true ∨ y (b+3)=false) := by
  have l : Lower y b 9 := by
    intro i
    rw [h _ (by omega),a.1]
  have d : y (b+1) ≠ y (b+2) := by
    rw [h _ (by omega),h _ (by omega)]
    exact a.layout.1
  have r := two l d
  rw [h (b+2) (by omega)] at r
  exact r

theorem Primed.release (a : Primed x b 9) (quiet : Quiet x b 3)
    (h : Matches x y b) :
    x (b+3)=true ∧ (First y b 2 ↔ y (b+3)=false) := by
  have l : x (b+3)=true := by
    cases e : x (b+3) with
    | true => rfl
    | false => exact False.elim (quiet 2 (by decide) ((a.atNine rfl).mpr e).1)
  have d : x (b+2)≠true := fun u => Bool.false_ne_true ((a.layout.2 u).symm.trans l)
  exact ⟨l,by rw [(a.switch h).2,or_iff_right d]⟩

/-- A comparison copy may replace the entire suffix from b+3
onward on any future phase-nine tick of an indefinitely quiet run. -/
theorem diagnostic (a : Primed x b p) (q : ∀ i, ¬hit (run x i) b)
    (e : (p+t)%13=9) (h : Matches (run x t) y b) :
    run x t (b+3)=true ∧ (First y b 2 ↔ y (b+3)=false) := by
  have s : Primed (run x t) b 9 := by
    have w := a.wait (t:=t) (fun i _ => q i)
    refine ⟨w.1.phase e,?_⟩
    have d := w.2
    rw [bound,depth,e] at d
    exact d
  exact s.release (by intro i _; rw [←run_add];exact q _) h

end Window
end Rule30.Coupler

import Rule30.ForwardLoomBlinkCode

/-! Both the one-cell output and the signed transition work for
arbitrary cyclic tag programs and arbitrarily many earlier writes.
The one-cell option has a fixed delay per command, independent of
the actual head. The signed option has no delay selection. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch phase cost crossed)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live elapsed state reaches)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rule30.Plan (Target)

def flag (p : Target) (i : Nat) := decide (phase p.prog (3*i)=p.mark)
def plan (p : Target) := signed (flag p)

variable (p : Target) (w : Word) {i : Nat} {b : Bool} {v : Word} {c a : Clock}

theorem read (u : Window c a i) (f : Built (plan p) a i) (e : c.E=launch 0 w)
    (l : live p.prog w i) (g : (state p.prog w i).tape=b::v) :
    let t := time p c w i
    let r := slot c i+↑t
    let x := run c.x t
    x r=b ∧ (falling x r ↔ p.marked (state p.prog w i)) ∧
      (rising x r ↔ b=true ∧ (state p.prog w i).phase≠p.mark) := by
  obtain ⟨z,d⟩ := reaches l
  rw [←e,g] at d
  have h := u.live f d
  obtain ⟨j,k⟩ := edges h
  refine ⟨h.head,j.trans ?_,k.trans ?_⟩
  · change _ ↔ _=p.mark ∧ _=some true
    rw [z,g]
    simp [flag,and_comm]
  rw [z]
  simp [flag]

theorem actual (n : Nat) (q : i≤n) (l : live p.prog w i)
    (g : (state p.prog w i).tape=b::v) :
    let f := controls p.prog (plan p)
    let a := board p.prog (plan p) n
    let t := time p a w i
    let r := slot a i+↑t
    let x := run ((code p.prog f n).row w) t
    x r=b ∧ (falling x r ↔ p.marked (state p.prog w i)) ∧
      (rising x r ↔ b=true ∧ (state p.prog w i).phase≠p.mark) := by
  have h := read p w (finite p.prog (plan p) n w q)
    (calibrated p.prog (plan p) n q) rfl l g
  dsimp only [time] at h ⊢
  rw [clock,(panel p.prog (controls p.prog (plan p)) n).locationAt n (launch 0 w) q] at h
  rw [encoded]
  exact h

theorem unbounded (l : live p.prog w i) (g : (state p.prog w i).tape=b::v) :
    let c := infinite p.prog (controls p.prog (plan p)) w
    let t := time p c w i
    let r := slot c i+↑t
    let x := run c.x t
    x r=b ∧ (falling x r ↔ p.marked (state p.prog w i)) ∧
      (rising x r ↔ b=true ∧ (state p.prog w i).phase≠p.mark) :=
  read p w (pointwise p.prog (plan p) w i)
    (calibrated p.prog (plan p) i (Nat.le_refl _)) rfl l g

theorem cell (f : Glass.Rule) (n : Nat) (q : i≤n) (l : live p.prog w i)
    (g : (state p.prog w i).tape=b::v) :
    let u := controls p.prog (flat f)
    let a := board p.prog (flat f) n
    let t := time p a w i+lag a f i
    run ((code p.prog u n).row w) t (slot a i+↑t-2)=f i b := by
  obtain ⟨_,d⟩ := reaches l
  rw [g] at d
  have h := single (finite p.prog (flat f) n w q)
    (calibrated p.prog (flat f) n q) (n:=elapsed p.prog w i) d
  dsimp only [time] at h ⊢
  rw [clock,(panel p.prog (controls p.prog (flat f)) n).locationAt n (launch 0 w) q] at h
  rw [encoded]
  exact h

end Rule30.ForwardLoom.Blink

import Rule30.HiddenTileBufferGuard

/-! An arbitrary finite list of commands updates a live carry.
At every boundary the next command's packet and the current signal
are available in the actual orbit, regardless of all past values. -/
namespace Rule30.HiddenTile.Buffer
open Register (detector)
open Ruler (frame)

def origin (n k : Nat) := center n+141*↑k
def duration (k : Nat) := 830*k
def margin (k : Nat) := 913*k+5
def read (k : Nat) := duration k+endTime (margin k)+1

def applyAll (e : Bool) : List Command → Bool
  | [] => e
  | a::rs => applyAll (a.next e) rs

def chain (n : Nat) : List Command → Row
  | [] => terminal n
  | a::rs => paint (origin n (a::rs).length) a (chain n rs)

def State (x : Row) (n : Nat) (e : Bool) (rs : List Command) :=
  Signal x (origin n rs.length) e ∧ ∀ i, i<origin n rs.length → x i=chain n rs i

variable {x : Row} {n : Nat} {e : Bool} {a : Command} {rs : List Command}

theorem State.ready (p : State x n e (a::rs)) :
    Ready x (origin n (a::rs).length) e a (chain n rs) := p

theorem State.next (p : State x n e (a::rs)) :
    State (run x 830) n (a.next e) rs := by
  have h := p.ready.advance
  rw [show origin n (a::rs).length-141=origin n rs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem across (as : List Command) (p : State x n e (as++rs)) :
    State (run x (duration as.length)) n (applyAll e as) rs := by
  induction as generalizing x e with
  | nil => exact p
  | cons b as ih =>
    rw [List.cons_append] at p
    rw [applyAll,show duration (b::as).length=830+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem State.complete (p : State x n e rs) :
    Final (run x (duration rs.length)) n (applyAll e rs) := by
  have h := across (rs:=[]) rs ((List.append_nil rs).symm ▸ p : State x n e (rs++[]))
  unfold State at h
  rw [show origin n ([] : List Command).length=center n by simp [origin],chain] at h
  exact h

theorem State.correct (p : State x (margin rs.length) e rs) (t : Nat) :
    detector.fires (run x t) ↔ t=read rs.length ∧ applyAll e rs=true := by
  have f := p.complete
  unfold read
  by_cases l : t<duration rs.length
  · exact iff_of_false (f.quiet (by unfold duration margin;omega) l) (by omega)
  let u := t-duration rs.length
  rw [show t=duration rs.length+u by unfold u;omega,run_add,f.correct (by unfold margin;omega)]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b⟩

theorem State.pulse (p : State x n e rs) :
    Strip (run x (wait e)) (origin n rs.length+↑(wait e)) 13 Pace.mark := by
  have h : Pace.Hot (frame x (wait e)) (origin n rs.length) [] := ⟨trivial,p.1.2⟩
  exact location h.word

end Rule30.HiddenTile.Buffer

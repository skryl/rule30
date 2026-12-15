import Rule30.HiddenTileTurnDock

/-! A fresh bit is present at each intermediate boundary. Each
individual boundary can directly accept either value with no
assumptions on its right side. -/
namespace Rule30.HiddenTile.Turn
open Register (detector)
open Restart (Past base)

def origin (n k : Nat) := port n+59*↑k
def duration (k : Nat) := 78*k
def margin (k : Nat) := 86*k+80
def read (k : Nat) := report (margin k) (duration k)

def applyAll (b : Bool) : List Command → Bool
  | [] => b
  | a::rs => applyAll (a.action b) rs

def chain (n : Nat) : List Command → Row
  | [] => dock n
  | a::rs => paint (origin n (a::rs).length) a (chain n rs)

def State (x : Row) (n : Nat) (b : Bool) (rs : List Command) :=
  x (origin n rs.length)=b ∧ ∀ i<origin n rs.length, x i=chain n rs i

variable {x : Row} {n : Nat} {b : Bool} {a : Command} {rs : List Command}

theorem State.ready (p : State x n b (a::rs)) :
    Ready x (origin n (a::rs).length) b a (chain n rs) := p

theorem State.next (p : State x n b (a::rs)) :
    State (run x 78) n (a.action b) rs := by
  have h := p.ready.next
  rw [show origin n (a::rs).length-59=origin n rs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem across (as : List Command) (p : State x n b (as++rs)) :
    State (run x (duration as.length)) n (applyAll b as) rs := by
  induction as generalizing x b with
  | nil => exact p
  | cons c as ih =>
    rw [List.cons_append] at p
    rw [applyAll,show duration (c::as).length=78+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem State.change (p : State x n b rs) (v : Bool) :
    State (Register.set x (origin n rs.length) v) n v rs := by
  constructor
  · simp [Register.set]
  intro i hi
  rw [Register.set,if_neg (by omega),p.2 _ hi]

theorem State.correct (p : State x n b rs) (m : margin rs.length≤n) (t : Nat) :
    detector.fires (run x t) ↔ t=report n (duration rs.length) ∧ applyAll b rs=true := by
  have q := across (rs:=[]) rs (b:=b) (by rwa [List.append_nil] : State x n b (rs++[]))
  rw [State,show origin n ([] : List Command).length=port n by simp [origin],chain] at q
  apply alarm _ (by unfold margin at m;unfold duration;omega)
  rw [run_add,←q.1]
  exact docked q.2

theorem State.exposed (as : List Command) (p : State x n b (as++rs)) :
    run x (duration as.length) (origin n rs.length)=applyAll b as :=
  (across as p).1

theorem State.diagnostic (as : List Command) (p : State x n b (as++rs))
    (m : margin rs.length≤n) (v : Bool) (s : Nat) :
    detector.fires (run (Register.set (run x (duration as.length)) (origin n rs.length) v) s) ↔
      s=report n (duration rs.length) ∧ applyAll v rs=true :=
  ((across as p).change v).correct m s

theorem west (n : Nat) (rs : List Command) :
    Past (chain n rs) (base (extent n (duration rs.length))) := by
  induction rs with
  | nil => exact lower n
  | cons a rs ih =>
    let j := origin n (a::rs).length
    have l : base (extent n (duration rs.length))≤j-59 := by
      unfold base j origin port Buffer.center
      rw [List.length_cons];omega
    have z := ih.underneath l tone 78
    rw [show base (extent n (duration (a::rs).length))=
      base (extent n (duration rs.length))-4*↑(78:Nat) by
      unfold base extent duration;rw [List.length_cons];omega]
    intro i hi
    rw [chain,paint,if_pos (by change i<j-137;omega)]
    exact z _ hi

end Rule30.HiddenTile.Turn

import Rule30.CompassBellCrestPivotPortMux

namespace Rule30.HiddenTile.Difference.Pivot.Port
open Restart (Past)
open Buffer (spanTime)

def margin (k : Nat) := 8*k+80
def duration (k : Nat) := 7*k

def applyAll (s : Bool) : List Card → Bool
  | [] => s
  | c::rs => applyAll (c.use s) rs

def origin (n k : Nat) := port n+7*↑k

def chain (a b : Bool) (n : Nat) : List Card → Row
  | [] => dock a b n
  | c::rs => paint (origin n (c::rs).length) c (chain a b n rs)

def State (x : Row) (a b : Bool) (n : Nat) (s : Bool) (rs : List Card) :=
  x (origin n rs.length)=s ∧ ∀ i<origin n rs.length,x i=chain a b n rs i

variable {x : Row} {n : Nat} {a b s : Bool} {c : Card} {rs : List Card}

theorem State.ready (p : State x a b n s (c::rs)) :
    Prepared x (origin n (c::rs).length) s c (chain a b n rs) := p

theorem State.cells (p : State x a b n s (c::rs)) :
    let j := origin n (c::rs).length
    x (j-4)=c.first ∧ x (j-7)=(!c.second) ∧ x j=s := p.ready.cells

theorem State.edit (p : State x a b n s (c::rs)) (l r f : Bool) :
    State (Port.edit x (origin n (c::rs).length) l r f)
      a b n (s ^^ f) (c.flip l r::rs) :=
  p.ready.variants l r f

theorem State.next (p : State x a b n s (c::rs)) :
    State (run x 7) a b n (c.use s) rs := by
  have h := p.ready.next
  rw [show origin n (c::rs).length-7=origin n rs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem across (as : List Card) (p : State x a b n s (as++rs)) :
    State (run x (duration as.length)) a b n (applyAll s as) rs := by
  induction as generalizing x s with
  | nil => exact p
  | cons c as ih =>
    rw [List.cons_append] at p
    rw [applyAll,show duration (c::as).length=7+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem State.replace (p : State x a b n s rs) (v : Bool) :
    State (Register.set x (origin n rs.length) v) a b n v rs := by
  constructor
  · simp [Register.set]
  intro i hi
  rw [Register.set,if_neg (by omega),p.2 _ hi]

theorem State.finish (p : State x a b n s rs) :
    Final (run x (duration rs.length+69)) a b n (applyAll s rs) := by
  have q := across (rs:=[]) rs (s:=s) (by rwa [List.append_nil] : State x a b n s (rs++[]))
  rw [State,show origin n ([] : List Card).length=port n by simp [origin],chain] at q
  rw [run_add,←q.1]
  exact docked q.2

theorem State.correct (p : State x a b n s rs) (m : margin rs.length≤n) :
    Outcome x 0 (answer a b (applyAll s rs))
      (contact n (duration rs.length)+due a b (applyAll s rs) false) :=
  p.finish.alarm (by unfold margin at m;unfold duration;omega)

theorem State.exposed (as : List Card) (p : State x a b n s (as++rs)) :
    run x (duration as.length) (origin n rs.length)=applyAll s as :=
  (across as p).1

theorem State.diagnostic (as : List Card) (p : State x a b n s (as++rs))
    (m : margin rs.length≤n) (v : Bool) :
    detector.eventually (Register.set (run x (duration as.length)) (origin n rs.length) v) ↔
      answer a b (applyAll v rs)=true :=
  outcome (((across as p).replace v).correct m)

theorem State.intervene (as : List Card) (p : State x a b n s (as++c::rs))
    (m : margin (c::rs).length≤n) (l r f : Bool) :
    let j := origin n (c::rs).length
    let z := Port.edit (run x (duration as.length)) j l r f
    let v := (c.flip l r).use (applyAll s as ^^ f)
    run z 7 (j-7)=v ∧
      Outcome z 0 (answer a b (applyAll v rs))
        (contact n (duration (c::rs).length)+due a b (applyAll v rs) false) := by
  have h := (across as p).edit l r f
  exact ⟨h.ready.next.1,h.correct m⟩

theorem State.literal (p : State x a b n s rs) (h : 0<n) :
    let y := run x (contact n (duration rs.length))
    y (-28)=(!a) ∧ y (-21)=b ∧ y (-9)=applyAll s rs := by
  dsimp only [contact]
  rw [run_add]
  exact source p.finish.ready (p.finish.arrive h)

theorem State.test (p : State x a b n s rs) (h : 0<n) (l r f : Bool) :
    let y := run x (contact n (duration rs.length))
    Outcome (change y l r f) 0 (answer (a ^^ l) (b ^^ r) (applyAll s rs ^^ f))
      (due (a ^^ l) (b ^^ r) (applyAll s rs) f) := by
  dsimp only [contact]
  rw [run_add]
  exact control p.finish.ready (p.finish.arrive h) l r f

theorem west (a b : Bool) (n : Nat) (rs : List Card) :
    Past (chain a b n rs) (Restart.base (extent n (duration rs.length))) := by
  induction rs with
  | nil => exact lower a b n
  | cons c rs ih =>
    let j := origin n (c::rs).length
    have l : Restart.base (extent n (duration rs.length))≤j-7 := by
      unfold Restart.base j origin port center
      rw [List.length_cons];omega
    have z := ih.underneath l tone 7
    rw [show Restart.base (extent n (duration (c::rs).length))=
      Restart.base (extent n (duration rs.length))-4*↑(7:Nat) by
      unfold Restart.base extent contact duration;rw [List.length_cons];omega]
    intro i hi
    rw [chain,paint,if_pos (by change i<j-14;omega)]
    exact z _ hi

end Rule30.HiddenTile.Difference.Pivot.Port

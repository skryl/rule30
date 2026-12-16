import Rule30.CyclicScanVoteGate

/-! Independent physical votes at consecutive western receivers.
Each stage has two literal pins. Only its live third bit depends on
the outcome of the preceding stage. The exterior east of that bit is free. -/
namespace Rule30.CyclicScan.Vote
open HiddenTile Ruler
set_option Elab.async false

def prepare (j : Int) : List Pins → Row → Row
  | [], y => y
  | p::cs, y => lay j p (prepare (j-15) cs y)

def fold : List Pins → Bool → Bool
  | [], e => e
  | p::cs, e => fold cs (majority p.1 p.2 e)

theorem prepare.reserve (j : Int) (cs : List Pins) (y : Row)
    (r : y (j-15*↑cs.length-2)=true) : prepare j cs y (j-2)=true := by
  cases cs with
  | nil => simpa [prepare] using r
  | cons p cs => exact laid _ _ _

theorem prepare.append (j : Int) (u v : List Pins) (y : Row) :
    prepare j (u++v) y=prepare j u (prepare (j-15*↑u.length) v y) := by
  induction u generalizing j with
  | nil => simp [prepare]
  | cons p u ih =>
    rw [List.cons_append,prepare,prepare,ih,List.length_cons,
      show j-15-15*↑u.length=j-15*↑(u.length+1) by omega]

theorem fold.append (u v : List Pins) (e : Bool) :
    fold (u++v) e=fold v (fold u e) := by
  induction u generalizing e with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,fold,fold,ih]

variable {x y : Row} {j : Int} {e : Bool} {cs : List Pins}

theorem Ready.through (h : Ready x j (prepare j cs y) e) (r : y (j-15*↑cs.length-2)=true) :
    Ready (run x (15*cs.length)) (j-15*↑cs.length) y (fold cs e) := by
  induction cs generalizing x j e with
  | nil => simpa [prepare,fold,run] using h
  | cons p cs ih =>
    rw [List.length_cons,
      show j-15*↑(cs.length+1)-2=j-15-15*↑cs.length-2 by omega] at r
    rw [List.length_cons,show 15*(cs.length+1)=15+15*cs.length by omega,
      show j-15*↑(cs.length+1)=j-15-15*↑cs.length by omega,run_add,fold]
    rw [prepare] at h
    exact ih (h.step (prepare.reserve _ _ _ r)) r

theorem Ready.prefix {u v : List Pins} (h : Ready x j (prepare j (u++v) y) e)
    (r : y (j-15*↑(u++v).length-2)=true) :
    let i := j-15*↑u.length
    Ready (run x (15*u.length)) i (prepare i v y) (fold u e) := by
  rw [prepare.append] at h
  rw [List.length_append] at r
  exact h.through (prepare.reserve _ _ _ (by
    rw [show j-15*↑u.length-15*↑v.length-2=j-15*↑(u.length+v.length)-2 by omega]
    exact r))

theorem Ready.inspect {u v : List Pins} {p : Pins}
    (h : Ready x j (prepare j (u++p::v) y) e)
    (r : y (j-15*↑(u++p::v).length-2)=true) :
    let i := j-15*↑u.length
    let z := run x (15*u.length)
    z (i-13)=p.1 ∧ z (i-10)=p.2 ∧ z i=fold u e ∧
      run x (15*u.length+15) (i-15)=majority p.1 p.2 (fold u e) := by
  have a := h.prefix r
  dsimp only [prepare] at a
  exact ⟨a.read.1,a.read.2.1,a.read.2.2,by
    rw [run_add]
    apply (a.step _).2.2
    apply prepare.reserve
    rw [List.length_append,List.length_cons] at r
    exact Eq.trans (congrArg y (by omega)) r⟩

end Rule30.CyclicScan.Vote

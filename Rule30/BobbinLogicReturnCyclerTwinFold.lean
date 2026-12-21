import Rule30.BobbinLogicReturnCyclerTwinTrim
import Rule30.BobbinLogicReturnCountdown

/-! Eliminate the intermediate front controller from a head/take
cycle. Trailing passive zeros are lifted to an active staircase on
the next half of the cycle, so they leave the canonical form intact. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
set_option Elab.async false

def tailOut (s : Digit) (w : Tape) :=
  let u := send 4 (below w (path false s))
  core true u.write u.ones

theorem promoteZero {s : Digit} (l : Legal s) :
    act [0] (required false s)=required false s ∧
    below [0] (required false s)=Five.unit := by
  have g : Drift.Sends (enter false s (mode false s)) [2]
      (enter false s (mode false s)) Five.unit := load true (mode false s) l 1
  have e : enter false s (mode false s)=4::required false s := by
    unfold required
    rw [startEnter]
    rfl
  rw [Drift.Sends,e,act,below] at g
  exact ⟨(List.cons.inj g.1).2,g.2⟩

variable {s r : Digit} {w u : Tape}

theorem advanceZero (l : Legal s) (g : act w (path false s)=required false s) :
    act (w++[0]) (path false s)=required false s ∧
    tailOut s (w++[0])=tailOut s w := by
  obtain ⟨a,b⟩ := promoteZero l
  refine ⟨by rw [Action.append,g,a],?_⟩
  have z : ∀i : Digit, (send i Five.unit).ones=[i+1] ∧
      (send i Five.unit).write=onward true i := by decide
  unfold tailOut
  dsimp only
  rw [Action.below.product,g,b,send.append]
  simp only [pre,(z _).1,(z _).2,shorten]

theorem appendZeros (l : Legal s) (g : act w (path false s)=required false s) (k : Nat) :
    act (w++Reel.ticks 0 k) (path false s)=required false s ∧
    tailOut s (w++Reel.ticks 0 k)=tailOut s w := by
  induction k with
  | zero => simpa only [Reel.ticks,rep,List.append_nil] using And.intro g (rfl : tailOut s w=_)
  | succ k ih =>
    rw [Reel.ticks,Action.rep.back,←List.append_assoc]
    obtain ⟨a,b⟩ := advanceZero l ih.1
    exact ⟨a,b.trans ih.2⟩

theorem through (l : Legal s) (g : act w (path false s)=required false s)
    (h : act u (path false s)=required false s)
    (t : ∃i j, w++Reel.ticks 0 i=u++Reel.ticks 0 j) : tailOut s w=tailOut s u := by
  obtain ⟨i,j,e⟩ := t
  exact ((appendZeros l g i).2.symm.trans (congrArg (tailOut s) e)).trans
    (appendZeros l h j).2

theorem reflected {a : Tape} {i : Nat}
    (h : act (a++Reel.ticks 0 i) (path false s)=required false s)
    (l : Legal s) : act a (path false s)=required false s := by
  have z : Drift.Sends (required false s) [0] (required false s) Five.unit := promoteZero l
  have g := (Scale.copies z i).1
  rw [Action.append] at h
  exact Stack.Countdown.cancel (h.trans g.symm)

variable {c v : Control}

theorem see (h : Check false (mode false s) s v c) :
    act (profile v) (path false s)=required false s ∧
    tailOut s (profile v)=core true (endpoint c) (profile c) := by
  have e : marker s (mode false s)=4::path false s := by
    unfold path
    rw [startMarker]
    rfl
  have z := h.1.1
  have y : enter false s (mode false s)=4::required false s := by
    unfold required
    rw [startEnter]
    rfl
  rw [e,y,act] at z
  refine ⟨(List.cons.inj z).2,?_⟩
  have t := (checked h (show 0<1 by decide)).same
  unfold endpoint residual profile at t
  rw [e,below] at t
  exact t

def first (signal : Bool) (r : Digit) := Turing.push signal false r

def beginAt (signal : Bool) (r : Digit) := (marker r (first signal r)).tail++[4]
def endAt (signal : Bool) (r : Digit) := (enter true r (first signal r)).tail++[4]

def Round (f : Tape) (signal : Bool) (r s : Digit) : Prop :=
  let g := below f (beginAt signal r)
  act f (beginAt signal r)=endAt signal r ∧
  act g (path false s)=required false s ∧
  tailOut s g=core true 4 f

instance (f : Tape) (signal : Bool) (r s : Digit) : Decidable (Round f signal r s) := by
  unfold Round
  infer_instance

theorem fold {signal : Bool} (b : Legal s)
    (h : Check true (first signal r) r c v) (k : Check false (mode false s) s v c) :
    Round (profile c) signal r s := by
  obtain ⟨m,t⟩ := pushCut h (show 0<625 by decide) (point k.1)
  obtain ⟨g,o⟩ := see k
  rw [point h.1] at o
  have j : act (below (profile c) (beginAt signal r)) (path false s)=required false s := by
    obtain ⟨i,j,e⟩ := t
    apply reflected (i:=i) _ b
    unfold beginAt path
    rw [e]
    exact (appendZeros b g j).1
  exact ⟨m,j,(through b j g t).trans o⟩

open Turing

def Six (f : Tape) (signal : Bool) :=
  ∀ i : Fin 3, ∀ j : Fin 2, Round f signal ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

instance (f : Tape) (signal : Bool) : Decidable (Six f signal) := by unfold Six;infer_instance

theorem six {signal : Bool}
    (h : ∀ i : Fin 3, let d : Digit := ⟨i.val,by omega⟩
      Check true (first signal d) d c v)
    (k : ∀ j : Fin 2, let d : Digit := ⟨j.val,by omega⟩
      Check false (mode false d) d v c) : Six (profile c) signal := by
  intro i j
  exact fold (by unfold Legal;dsimp;omega) (h i) (k j)

variable {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}

theorem live (h : passes p u) (s : σ) (m : p s false=some ⟨s,false,false⟩) :
    Six (profile (u (.head (some s) false))) false := by
  apply six (v:=u (.take (some s)))
  · intro i
    have z := (h.2 s).1 false i
    simp only [Turing.code,total,m,report,nextPhase,Bool.false_eq_true,if_false] at z
    exact z
  · intro j
    have z := (h.2 s).2.2 ⟨j.val,by omega⟩
    have e : sense ⟨j.val,by omega⟩=false := (show ∀ k : Fin 2,
      sense ⟨k.val,by omega⟩=false by decide) j
    simp only [Turing.code,nextPhase,e] at z
    exact z

theorem stopped (h : passes p u) :
    Six (profile (u (.head none false))) true := by
  apply six (v:=u (.take none))
  · intro i
    exact h.1.1 false i
  · intro j
    have z := h.1.2.2 ⟨j.val,by omega⟩
    have e : sense ⟨j.val,by omega⟩=false := (show ∀ k : Fin 2,
      sense ⟨k.val,by omega⟩=false by decide) j
    simp only [Turing.code,nextPhase,e] at z
    exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front

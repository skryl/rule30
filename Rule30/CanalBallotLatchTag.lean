import Rule30.CanalBallotLatchTape

/-! Exact readings up to first empty, or forever on the same
two-site clock. The delayed veto changes the slot that decides
whether the computation survives command 20. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Meter.Thirteen
open Cycle (solo pair)
open Poll (post)
set_option Elab.async false

def halt (a v : Bool) := Release.halt (!a) true v
def Covers (a v e : Bool) (k : Nat) := k≤20 ∨ result a v e=false

variable {x : Row} {b s : Int} {a v e : Bool} {k i m t : Nat}

theorem outcome (a v : Bool) : halt a v ↔ (a && !v)=true := by
  rw [halt,Release.outcome]
  cases a <;> cases v <;> decide

theorem periodic (r : (a && !v)=false) (i : Nat) :
    (source a v (21+3*i)).tape=pair ∧ (source a v (22+3*i)).tape=solo ∧
    (source a v (23+3*i)).tape=solo := by
  have j : Pending.active (!a) true v false false=false := by
    cases a <;> cases v <;> first | rfl | contradiction
  have branch (k : Nat) :
      source a v (20+k)=Cycle.current (false,false) (8+k) := by
    rw [source,←Release.ordinary,Release.expected,if_neg (by omega),if_neg (by omega),
        Nat.add_sub_cancel_left,Release.second,j,if_neg (by decide),Cycle.current,
        Flare.Focus.Path.state,Flare.Focus.Path.plus]
    cases a <;> cases v <;> rfl
  rw [show 21+3*i=20+(3*i+1) by omega,show 22+3*i=20+(3*i+2) by omega,
      show 23+3*i=20+(3*(i+1)) by omega,branch,branch,branch,
      ←Nat.add_assoc,←Nat.add_assoc]
  exact ⟨(Cycle.cycle (by decide) i).2.1,(Cycle.cycle (by decide) i).2.2,
    (Cycle.cycle (by decide) (i+1)).1⟩

theorem Seed.clock (h : Seed x b a v) (r : result a v e=false) (t : Nat) :
    Lower (path x (b-41) e t) (b-41) (12+t) := by
  induction t with
  | zero => exact (Junction.seenOf h.begin).1
  | succ t ih =>
    have j := h.deny r 0 t
    rw [show b-41-41*↑(0:Nat)=b-41 by omega] at j
    have g := ih.next j
    intro k
    rw [pathStep _ _ _ _ (by omega),←Nat.add_assoc]
    exact g k

theorem Seed.suffix (h : Seed x b a v) (r : result a v e=false) (l : 21≤k) :
    read (path x (b-41) e) (b-41) k=(source a (v ^^ e) k).tape := by
  let n := (k-21)/3
  obtain ⟨p,j,f⟩ := periodic (a:=a) (v:=v ^^ e) r n
  rw [read,tape,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Release.readCell (h.clock r _)]
  have w : date k=233+13*n+(if (k-21)%3=0 then 0 else if (k-21)%3=1 then 1 else 11) :=
    if_neg (by omega)
  unfold ground field
  by_cases z : (k-21)%3=0
  · rw [show (12+date k)%13=11 by rw [w,if_pos z];omega,
      show k=21+3*n by unfold n;omega,p]
    decide +kernel
  by_cases g : (k-21)%3=1
  · rw [show (12+date k)%13=12 by rw [w,if_neg z,if_pos g];omega,
      show k=22+3*n by unfold n;omega,j]
    decide +kernel
  rw [show (12+date k)%13=9 by rw [w,if_neg z,if_neg g];omega,
    show k=23+3*n by unfold n;omega,f]
  decide +kernel

theorem Seed.display (h : Seed x b a v) (e : Bool) (k : Nat) (d : Covers a v e k) :
    read (path x (b-41) e) (b-41) k=(source a (if k<19 then v else v ^^ e) k).tape := by
  by_cases z : k<19
  · rw [if_pos z];exact h.boot e z
  rw [if_neg z]
  by_cases l : k=19
  · subst k;exact (h.lead e).1
  by_cases w : k=20
  · subst k;exact (h.lead e).2
  exact h.suffix (d.resolve_left (by omega)) (by omega)

theorem Seed.exhausted (h : Seed x b a v) (r : result a v e=true) :
    FirstAt (fun k => read (path x (b-41) e) (b-41) k=[]) 20 := by
  constructor
  · dsimp only
    rw [(h.lead e).2]
    cases a <;> cases v <;> cases e <;> first | rfl | contradiction
  intro k u
  dsimp only
  rw [h.display e k (.inl (by omega)),source,←Release.ordinary]
  exact Release.short _ _ _ _ _ u

theorem Seed.infinite (h : Seed x b a v) (r : result a v e=false) (k : Nat) :
    read (path x (b-41) e) (b-41) k≠[] := by
  rw [h.display e k (.inr r),source,←Release.ordinary]
  by_cases g : k<20
  · exact Release.short _ _ _ _ _ g
  rw [if_neg (by omega)]
  have w : Pending.active (!a) true (v ^^ e) false false=false := by
    cases a <;> cases v <;> cases e <;> first | rfl | contradiction
  exact Release.endless w k

theorem machine (h : Seed x (post m) a v) (l : 0<m) :
    (∀k, k≤20 ∨ ¬ halt a v →
      read (run x) (post m-41) k=(source a v k).tape) ∧
    ((∃t,Cycle.alarm (run x) t) ↔ halt a v) ∧
    (halt a v → Cycle.Miss (run x) (1677*m+216)) ∧
    (halt a v → FirstAt (fun k => read (run x) (post m-41) k=[]) 20) ∧
    (¬halt a v → ∀k,read (run x) (post m-41) k≠[]) := by
  obtain ⟨_,_,_,j,g,_⟩ := latch h l
  rw [outcome]
  refine ⟨fun k d => ?_,j,g,fun z => ?_,fun z => ?_⟩
  · have w := h.display false k (by simpa [Covers,result] using d)
    simpa [genuine] using w
  · simpa only [genuine] using h.exhausted (e:=false) (by simpa [result] using z)
  simpa only [genuine] using h.infinite (e:=false) (by simpa [result] using z)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch

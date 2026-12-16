import Rule30.CanalBallotPendingRoute
import Rule30.WatchHeadCanalMeterThirteenCycleStop

/-! Fixed site −3 recognizes exactly the infinite branch for all
three physical trials and all distances. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {b s i : Int} {p q c u v : Bool} {t m : Nat}

theorem step (x : Row) (s : Int) (u v : Bool) (t : Nat) (a : i≤s) :
    path x s u v (t+1) i=Rule30.step (path x s u v t) i := by
  by_cases f : t<52
  · rw [path,if_pos (by omega),path,if_pos (by omega),run]
  by_cases g : t=52
  · subst t
    change Gate.switch (run x 53) (s+19) u i=run x 53 i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  by_cases j : t<63
  · rw [path,if_neg (by omega),if_pos (by omega),path,if_neg (by omega),
      if_pos (by omega),show t+1-53=t-53+1 by omega,run]
  by_cases k : t=63
  · subst t
    change Gate.switch (decision x s u) (s+27) v i=decision x s u i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  rw [later _ _ _ _ (by omega),run,run]

theorem Seed.clock (h : Seed x (post m) p q c) (a : 0<m)
    (l : ∀j<t,¬hit (path x (post m-41) u v j) 0) :
    Lower (path x (post m-41) u v t) 0 (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [path,if_pos (by decide),run,h _ (by unfold post;omega),board,if_neg (by unfold post;omega),
      Junction.board,if_neg (by unfold post;omega),if_neg (by unfold post;omega),
      decide_eq_false (by unfold post;omega),Bool.xor_false,Poll.align,Poll.seaLower]
  | succ t ih =>
    have z := (ih (fun k r => l k (by omega))).next (l t (by omega))
    intro i
    rw [step _ _ _ _ _ (by unfold post;omega),←Nat.add_assoc]
    exact z i

theorem Seed.detect (h : Seed x (post m) p q c) (a : 0<m)
    (g : admissible u v=true) (r : active p q c u v=true) :
    Cycle.Miss (path x (post m-41) u v) (1677*m+late p q v+8) := by
  obtain ⟨w,y⟩ := h.deliver g r (13*m-1)
  let j := 129*m-1+late p q v/13
  have e : late p q v=0 ∨ late p q v=13 := by unfold late;split <;> simp
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega,
    show 129+late p q v+129*(13*m-1)=Cycle.date j+5 by unfold j Cycle.date;omega] at w y
  have z := Cycle.fromZero (j:=j) (y:=path x (post m-41) u v)
    (fun i l => h.clock a (t:=i) (fun k b => w.2 k (by omega)) 3)
    ⟨y.1,y.now.2⟩ (later _ _ _ _ (by unfold Cycle.date j;omega))
  rw [show 1677*m+late p q v+8=Cycle.date j+13 by unfold Cycle.date j;omega]
  exact z.2.2.2

theorem Seed.silent (h : Seed x (post m) p q c) (a : 0<m)
    (g : admissible u v=true) (r : active p q c u v=false) (t : Nat) :
    ¬Cycle.alarm (path x (post m-41) u v) t := by
  have z := h.deny g r (13*m-1)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z
  exact Cycle.dormant (fun i _ => h.clock a (t:=i) (fun k _ => z k) 3)

theorem receiver (h : Seed x (post m) p q c) (a : 0<m)
    (g : admissible u v=true) :
    let y := path x (post m-41) u v
    ((∃t,Cycle.alarm y t) ↔ ∀k, ¬CTS.halted (expected p q c u v k)) ∧
    (active p q c u v=true → Cycle.Miss y (1677*m+late p q v+8)) := by
  dsimp only
  refine ⟨?_,h.detect a g⟩
  cases r : active p q c u v with
  | true => exact iff_of_true ⟨_,(h.detect a g r).2.2.2.1⟩ (endless r)
  | false => exact iff_of_false (fun ⟨t,y⟩ => h.silent a g r t y) (fun z => z _ (done r).1)

theorem acknowledgment (h : Seed x (post m) p q c) (a : 0<m) :
    ((∃t,Cycle.alarm (run x) t) ↔ ¬halt p q c) ∧
    (¬halt p q c → Cycle.Miss (run x) (1677*m+8)) := by
  have z := receiver h a (u:=false) (v:=false) (by decide)
  rw [genuine] at z
  refine ⟨?_,fun f => z.2 ?_⟩
  · simpa only [ordinary,halt,Halts,not_exists,current,Flare.Focus.Path.state] using z.1
  rw [outcome] at f
  cases p <;> cases q <;> cases c <;> first | rfl | exact False.elim (f rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending

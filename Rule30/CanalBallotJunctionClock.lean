import Rule30.CanalBallotJunctionTag

/-! The same time-independent continuation detector is valid for
every participating input and each diagnostic substitution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {b s i : Int} {p q e u v : Bool} {t m : Nat}

theorem step (x : Row) (s : Int) (e u v : Bool) (t : Nat) (a : i≤s) :
    path x s e u v (t+1) i=Rule30.step (path x s e u v t) i := by
  by_cases f : t<13
  · rw [path,if_pos (by omega),path,if_pos (by omega),run]
  by_cases g : t=13
  · subst t
    change Gate.switch (run x 14) (s+34) e i=run x 14 i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  by_cases j : t<32
  · rw [path,if_neg (by omega),if_pos (by omega),path,if_neg (by omega),
      if_pos (by omega),show t+1-14=t-14+1 by omega,run]
  by_cases k : t=32
  · subst t
    change Gate.switch (prior x s e) (s+26) u i=prior x s e i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 33≤t by omega)
  rw [Nat.add_assoc,after33,after33]
  exact Repair.pathStep _ _ _ _ _ a

theorem Seed.clock (h : Seed x (post m) p q) (a : 0<m)
    (l : ∀i<t,¬hit (path x (post m-41) e u v i) 0) :
    Lower (path x (post m-41) e u v t) 0 (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [path,if_pos (by decide),run,h _ (by unfold post;omega),board,if_neg (by unfold post;omega),
      if_neg (by unfold post;omega),decide_eq_false (by unfold post;omega),
      Bool.xor_false,Poll.align,Poll.seaLower]
  | succ t ih =>
    have z := (ih (fun k r => l k (by omega))).next (l t (by omega))
    intro i
    rw [step _ _ _ _ _ _ (by unfold post;omega),←Nat.add_assoc]
    exact z i

theorem Seed.detect (h : Seed x (post m) p q) (a : 0<m)
    (g : allowed e u v=true) (r : result p q e u v=true) :
    Cycle.Miss (path x (post m-41) e u v) (1677*m+8) := by
  obtain ⟨w,y⟩ := h.deliver g r (13*m-1)
  let j := 129*m-1
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega,
    show 129+129*(13*m-1)=Cycle.date j+5 by unfold j Cycle.date;omega] at w y
  have z := Cycle.fromZero (j:=j) (y:=path x (post m-41) e u v)
    (fun i l => h.clock a (t:=i) (fun k b => w.2 k (by omega)) 3)
    ⟨y.1,y.now.2⟩ (Junction.later _ _ _ _ _ (by unfold Cycle.date j;omega))
  rw [show 1677*m+8=Cycle.date j+13 by unfold Cycle.date j;omega]
  exact z.2.2.2

theorem Seed.silent (h : Seed x (post m) p q) (a : 0<m)
    (g : allowed e u v=true) (r : result p q e u v=false) (t : Nat) :
    ¬Cycle.alarm (path x (post m-41) e u v) t := by
  have z := h.deny g r (13*m-1)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z
  exact Cycle.dormant (fun i _ => h.clock a (t:=i) (fun k _ => z k) 3)

theorem receiver (h : Seed x (post m) p q) (a : 0<m)
    (g : allowed e u v=true) :
    let y := path x (post m-41) e u v
    let d := choice p q ((e ^^ u) ^^ v)
    ((∃t,Cycle.alarm y t) ↔ ¬Cycle.halt d) ∧
    (¬Cycle.halt d → Cycle.Miss y (1677*m+8)) := by
  dsimp only
  rw [Cycle.outcome,(finalForm p q e u v).2.2]
  cases r : result p q e u v with
  | true =>
    have z := h.detect a g r
    exact ⟨iff_of_true ⟨_,z.2.2.2.1⟩ (by decide),fun _ => z⟩
  | false => exact ⟨iff_of_false (fun ⟨t,y⟩ => h.silent a g r t y) (by decide),
      fun z => False.elim (z rfl)⟩

theorem acknowledgment (h : Seed x (post m) p q) (a : 0<m) :
    ((∃t,Cycle.alarm (run x) t) ↔ ¬Cycle.halt (p,q)) ∧
    (¬Cycle.halt (p,q) → Cycle.Miss (run x) (1677*m+8)) := by
  have z := receiver h a (e:=false) (u:=false) (v:=false) (by decide)
  rw [genuine] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction

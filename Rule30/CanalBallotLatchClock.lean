import Rule30.CanalBallotLatchRoute
import Rule30.WatchHeadCanalMeterThirteenCycleStop

/-! A stationary four-bit alarm observes both vetoes. Neither contact
time nor sender distance is supplied to the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def arrival (m : Nat) (e : Bool) := 1677*m + (if e then 182 else 208)

variable {x : Row} {y : Nat → Row} {m k i t : Nat} {a v e : Bool} {s j : Int}

theorem external (x : Row) (k t : Nat) (s : Int) (l : j<s) :
    Repair.intervene x k s (t+1) j=Rule30.step (Repair.intervene x k s t) j := by
  unfold Repair.intervene
  by_cases g : t+1<k
  · rw [if_pos g,if_pos (by omega),run]
  by_cases h : t+1=k
  · subst k
    rw [if_neg (by omega),if_pos (by omega),Nat.sub_self,run,Gate.switch,
      decide_eq_false (by omega),Bool.false_and,Bool.xor_false,run]
  rw [if_neg g,if_neg (by omega),show t+1-k=t-k+1 by omega,run]

theorem pathStep (x : Row) (s : Int) (e : Bool) (t : Nat) (l : j<s+13) :
    path x s e (t+1) j=Rule30.step (path x s e t) j := by
  cases e
  · rw [genuine,run]
  rw [changed]
  exact external _ _ _ _ l

theorem initial (h : Seed x (post m) a v) : Lower x 0 11 := by
  intro i
  rw [h _ (by unfold post;omega),board,if_neg (by unfold post;omega),
    if_neg (by unfold post;omega),decide_eq_false (by unfold post;omega),Bool.xor_false,
    Poll.align,Poll.seaLower]

theorem fixed (g : Lower (y 0) 0 11)
    (z : ∀t,∀j≤0,y (t+1) j=Rule30.step (y t) j)
    (l : ∀i<t,¬hit (y i) 0) : Lower (y t) 0 (11+t) := by
  induction t with
  | zero => exact g
  | succ t ih =>
    have r := (ih (fun i h => l i (by omega))).next (l t (by omega))
    intro j
    rw [z _ _ (by omega),←Nat.add_assoc]
    exact r j

theorem Seed.detect (h : Seed x (post m) a v) (l : 0<m) (r : result a v e=true) :
    Cycle.Miss (path x (post m-41) e) (arrival m e+8) := by
  obtain ⟨g,z⟩ := h.deliver r (13*m-1)
  let j := 129*m+(if e then 13 else 15)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega,
      show due e+129*(13*m-1)=Cycle.date j+5 by
       unfold due delay Cycle.date j;split <;> omega] at g z
  have a : Lower (path x (post m-41) e 0) 0 11 := Latch.initial h
  have w := Cycle.fromZero (j:=j) (y:=path x (post m-41) e)
    (fun i b => fixed a (fun t j u => pathStep _ _ _ _ (by unfold post;omega))
      (t:=i) (fun k c => g.2 k (by omega)) 3)
    ⟨z.1,z.now.2⟩ (later _ _ _ (by unfold j Cycle.date;omega))
  rw [show arrival m e+8=Cycle.date j+13 by unfold arrival j Cycle.date;split <;> omega]
  exact w.2.2.2

theorem Seed.silent (h : Seed x (post m) a v) (l : 0<m)
    (r : result a v e=false) (t : Nat) :
    ¬Cycle.alarm (path x (post m-41) e) t := by
  have z := h.deny r (13*m-1)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z
  have a : Lower (path x (post m-41) e 0) 0 11 := Latch.initial h
  exact Cycle.dormant (fun i _ => fixed a
    (fun k j u => pathStep _ _ _ _ (by unfold post;omega)) (t:=i) (fun k _ => z k) 3)

theorem Seed.suppress (h : Seed x (post m) true false) (l : 0<m) (u : i<10) (t : Nat) :
    ¬Cycle.alarm (Latch.cut x (post m-41) i) t := by
  have z := (h.cut u).2.2 (13*m-1)
  rw [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z
  have a : Lower (Latch.cut x (post m-41) i 0) 0 11 := by
    rw [Latch.cut,Repair.intervene,if_pos (by unfold lap;omega),run]
    exact Latch.initial h
  exact Cycle.dormant (fun j _ => fixed a
    (fun k p g => external _ _ _ _ (by unfold post;omega)) (t:=j) (fun k _ => z k) 3)

theorem receiver (h : Seed x (post m) a v) (l : 0<m) (e : Bool) :
    let y := path x (post m-41) e
    ((∃t,Cycle.alarm y t) ↔ y 232 (post m-41+6)=true) ∧
    (result a v e=true → Cycle.Miss y (arrival m e+8)) := by
  dsimp only
  rw [(h.contact e).2.2]
  refine ⟨?_,h.detect l⟩
  cases z : result a v e with
  | true => exact iff_of_true ⟨_,(h.detect l z).2.2.2.1⟩ rfl
  | false => exact iff_of_false (fun ⟨t,g⟩ => h.silent l z t g) (by decide)

theorem latch (h : Seed x (post m) a v) (l : 0<m) :
    let s := post m-41
    (∀i<4,run x (lap i) (s+6)=a) ∧
    run x 223 (s+13)=(!v) ∧ run x 232 (s+6)=(a && !v) ∧
    ((∃t,Cycle.alarm (run x) t) ↔ (a && !v)=true) ∧
    ((a && !v)=true → Cycle.Miss (run x) (1677*m+216)) ∧
    ((a && !v)=false → ∀i,run x (232+13*i) (s+6)=false) := by
  have z := receiver h l false
  have w := h.contact false
  dsimp only at z w
  rw [w.2.2,genuine] at z
  simp only [genuine,result,Bool.xor_false,arrival,if_false] at w z
  refine ⟨fun i u => ?_,w.2.1,w.2.2,z.1,?_,fun g i => ?_⟩
  · simpa only [genuine] using (h.held false u).1
  · rw [show 1677*m+216=1677*m+208+8 by omega]
    exact z.2
  have r : result a v false=false := by simpa [result] using g
  simpa only [genuine] using h.blocked r i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch

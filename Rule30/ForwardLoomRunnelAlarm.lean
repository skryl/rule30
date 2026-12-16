import Rule30.ForwardLoomRunnelPlan

/-! Every pre-release command is quiet. The final physical phase
makes the same pair of detectors recur on each successful return.
The negative case is silent for every ordinary time. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Bobbin.Fifo.Depth (tree stops)
open Plait (intact result period6)
open Spindle.Chain (foundAt)

def ring : Plait.Stream := fun _ => .probe
def dates (s t : Nat) := ∃k,t=s+(period6*k+952)

variable {x y : Row} {w : Script} {i j : Phase} {b : Bool}

theorem Ready.finish (g : Ready x w i) :
    Plait.Ready (run x (time w)) ring (execute w i) := by
  have a : Ready x (w++[]) i := by simpa
  have e : control []=Plait.control ring := by
    funext k
    rw [control,List.getElem?_nil]
    rfl
  have u := a.after
  rwa [Ready,e] at u

theorem repeatsEnd (b : Bool) (k : Nat) : Plait.eval ring (result b) k=result b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Plait.eval,ih];cases b <;> rfl

theorem trigger (g : Plait.Ready x ring (result b)) (t : Nat) :
    (found x t ↔ b=true ∧ dates 0 t) ∧
    (detector.fires (run x t) ↔ b=true ∧ dates 0 t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  have e (b : Bool) : result b=4 ↔ b=true := by cases b <;> decide
  constructor
  · rintro ⟨m,rfl,u⟩
    obtain ⟨k,rfl,_,v⟩ := (Plait.probeAt _ _ _).mp u
    rw [repeatsEnd,e] at v
    exact ⟨v,k,by unfold anchor period period6;omega⟩
  rintro ⟨v,k,rfl⟩
  exact ⟨6*k,by unfold anchor period period6;omega,
    (Plait.probeAt _ _ _).mpr ⟨k,rfl,rfl,by rw [repeatsEnd,e,v]⟩⟩

theorem Ready.alarm (g : Ready x w i) (e : execute w i=result b) (t : Nat) :
    (found x t ↔ b=true ∧ dates (time w) t) ∧
    (detector.fires (run x t) ↔ b=true ∧ dates (time w) t) := by
  by_cases l : t<time w
  · have u : ¬(b=true ∧ dates (time w) t) := by rintro ⟨_,_,v⟩;omega
    exact ⟨iff_of_false (g.early l).1 u,iff_of_false (g.early l).2 u⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have q := g.finish
  rw [e] at q
  rw [foundAt,run_add,(trigger q _).1,(trigger q _).2,dates,dates]
  simp

theorem Ready.first (g : Ready x w i) (e : execute w i=4) : Retry.First x (time w+952) := by
  have r (t : Nat) := g.alarm (b:=true) e t
  have u := (r (time w+952)).2.mpr ⟨rfl,0,by simp⟩
  refine ⟨confirmed u,u,fun t l => ?_⟩
  rw [(r _).1,(r _).2,and_self]
  rintro ⟨_,_,z⟩
  omega

theorem Ready.none (g : Ready x w i) (e : execute w i=0) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have r := g.alarm (b:=false) e t
  rw [r.1,r.2]
  simp

theorem Ready.coalesce (g : Ready x w i) (h : Ready y w j)
    (e : execute w i=execute w j) (t : Nat) : run x t sensor=run y t sensor := by
  by_cases l : t<time w
  · exact g.same h l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,run_add y]
  have q := g.finish
  rw [e] at q
  exact Seven.commonTrace q h.finish _

theorem depth {d a c n : Nat} (g : Loaded x d a c n)
    (l : min (tree a).length (tree c).length≤n) (t : Nat) :
    (found x t ↔ a=c ∧ dates (duration d n) t) ∧
    (detector.fires (run x t) ↔ a=c ∧ dates (duration d n) t) := by
  simpa only [lawOfDepth l,runTime] using Ready.alarm g (verdict _ _ _ _) t

theorem source (d a c : Nat) :
    stops (Plait.tape (2*a+d) (2*c+d)) ↔ 2*a=2*c := by
  rw [stops,Bobbin.Fifo.halt,Plait.scanned,Bobbin.Fifo.Depth.comparison]
  omega

theorem every (d a c t : Nat) :
    let x := board d (2*a) (2*c)
    let done := stops (Plait.tape (2*a+d) (2*c+d))
    let now := dates (duration d (tree (2*a)).length) t
    (found x t ↔ done ∧ now) ∧
    (detector.fires (run x t) ↔ done ∧ now) := by
  simp only [source]
  exact depth (installed _ _ _) (Nat.min_le_left _ _) t

theorem exact (d a c : Nat) :
    (∃t,detector.fires (run (board d (2*a) (2*c)) t)) ↔
      stops (Plait.tape (2*a+d) (2*c+d)) := by
  constructor
  · rintro ⟨t,h⟩
    exact ((every _ _ _ _).2.mp h).1
  intro h
  exact ⟨duration d (tree (2*a)).length+952,(every _ _ _ _).2.mpr ⟨h,0,by simp⟩⟩

end Rule30.ForwardLoom.Runnel

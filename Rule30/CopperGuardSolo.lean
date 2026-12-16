import Rule30.CopperGuardStation

/-!
Each affirmative single-cell trial requires the data ray to arrive.
The changed histories below are diagnostics, separate from the
untouched orbit in the equivalence theorem.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Queue (panel)
open CTS (initial next)
open Copper (site lag)

theorem splitWord (x : Row) (T : Nat) (c r : Int) (f d : Nat)
    (h : Prefix (fun i => run x (T+i) c) f) (l : f+4≤d) (u : d≤f+5)
    (e : r+↑(T+d)=c) (t : Nat) (a : t≤T+d) :
    ¬Single (fun i => altered x t r (T+i) c) := by
  intro g
  have v := (along x t r _ a).1
  rw [e] at v
  apply v
  refine decisive h ?_ g l u
  intro i k
  by_cases b : T+i<t
  · rw [altered,if_pos b]
  exact (along x t r _ (by omega)).2 _ (by omega)

variable (p : Target) (w : Word)

theorem exactSolo (n : Nat) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m t, At p w (4*m) t ∧ Solo p w m t n := by
  constructor
  · intro h
    obtain ⟨m,_,t,a,g⟩ := (detectsSolo p w n).mp h 0
    exact ⟨m,t,a,g⟩
  rintro ⟨m,t,a,g⟩
  obtain ⟨i,_,e⟩ := genuine p w a ((link p w a n).mp ((receiveSolo p w a n).1.mp g))
  exact ⟨i,e⟩

theorem vetoSolo {m t n : Nat} (h : At p w (4*m) t) (g : Solo p w m t n) :
    let q := panel (target p).prog
    let T := startTime p m t n
    let r := q.tap (12*m+1)
    let d := lag q (12*m+1)+2
    ∀ u≤T+d, ¬Single (fun i => altered (input p w) u r (T+i) (center p m t n+2)) := by
  let q := panel (target p).prog
  let j := 12*m+1
  let T := startTime p m t n
  have a : 4≤q.distance j := Nat.le_trans (by omega) (room q (12*m))
  have e : q.tap j+↑(T+(lag q j+2))=center p m t n+2 := by
    change _=site q j+↑T+2
    have := (q.geometry j).2.1
    unfold site lag;omega
  have z : Prefix (reading p w m t n) (prelude q j) := (receiveSolo p w h n).2 g
  exact splitWord _ T _ _ (prelude q j) (lag q j+2) z
    (by unfold prelude lag;omega) (by unfold prelude lag;omega) e

end Rule30.Rotor.Front.Pair.Compass.CopperGuard

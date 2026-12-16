import Rule30.CompassSirenWakeEcho
import Rule30.CompassSirenWakeEdit

/-!
The two-path interpreter takes only the dimensions of the table
and the initial Rule 30 row. It finds the actual Queue visits from
the missing highs and the header. On a marked run there are long
trains of exactly one signal per four visits. Each positive signal
can be disabled by changing one cell on that actual launch row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Queue (panel budget)
open Pulse (Word)
open Plan (Target)
open CTS (initial next)

def Listen (d : Nat) (x : Row) (t : Nat) :=
  Send (budget d 1) (frame x t)

def Alarm (size d : Nat) (x : Row) :=
  ∃ m t, Drive size d 0 x m t ∧ Listen d x t

def Sequence (size d : Nat) (x : Row) (n : Nat) :=
  ∃ m≥4*n, ∀ k<2^n, ∀ r<4,
    ∃ t≥m+4*k+r, Drive size d 0 x (m+4*k+r) t ∧ (Listen d x t ↔ r=1)

variable (p : Target) (w : Word)

theorem driven (m t : Nat) :
    let a := (target p).prog
    Drive a.size (Queue.data a).length 0 (input p w) m t ↔ At p w m t :=
  authentic (ready p w) _ _

theorem listen (t : Nat) :
    Listen (Queue.data (target p).prog).length (input p w) t ↔ Out p w t := by
  unfold Listen budget
  rw [Nat.mul_one];rfl

theorem alarm :
    let a := (target p).prog
    Halts next p.marked (initial p.prog w) ↔
      Alarm a.size (Queue.data a).length (input p w) := by
  simp only [Alarm,driven,listen,detects]

theorem runs :
    let a := (target p).prog
    Halts next p.marked (initial p.prog w) ↔
      ∀ n, Sequence a.size (Queue.data a).length (input p w) n := by
  simp only [Sequence,driven,listen,unbounded,Train]

theorem causal {m t : Nat}
    (a : Drive (target p).prog.size (Queue.data (target p).prog).length 0 (input p w) m t)
    (h : Listen (Queue.data (target p).prog).length (input p w) t) :
    let q := panel (target p).prog
    let x := frame (input p w) t
    ∃ j, let d := q.distance (j+4)
         let u := q.P*(2^j*9)
         pulse (frame x u) d=true ∧ pulse (frame (edit x d) u) d=false ∧
           Send q.P x ∧ ¬Send q.P (edit x d) := by
  have g := (driven p w m t).mp a
  obtain ⟨z,e⟩ := (qualified p w g).mp ((listen p w t).mp h)
  obtain ⟨j,_,f⟩ := (sound (ready p w) g).2
  rw [e] at f
  dsimp only
  rw [f]
  have b := suppress (target p).prog j z
  exact ⟨j,b.1,b.2.1,b.2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake

import Rule30.ForwardLoomSkeinContact

/-! On each selected lap, all three operands are earlier outputs.
Replacing any one of them by a single-cell change leaves the other
two contacts intact and reverses the next Rule 110 result. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Braid.Scan (rule110)

def probe (j : Fin 4) := [0,30,56,92][j.val]!
def expect (i : Phase) (j : Fin 4) := value i (if j=3 then 4 else j.val)
def point (r : Fin 3) : Fin 4 := ⟨r.val,by omega⟩
def recorded (z : Nat → Row) (j : Fin 4) := z (period*probe j) 7

variable {x : Row} {i : Phase}

theorem Ready.sees (g : Ready x i) (j : Fin 4) :
    recorded (run x) j=expect i j := by
  have e : ∀k : Fin 4,k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  rcases e j with a|a|a|a
  · rw [a];exact g.read 0
  · have h := (g.after 1).pins.2.1
    rw [←run_add] at h
    rw [a];exact h
  · have h := (g.after 2).pins.2.2.1
    rw [←run_add] at h
    rw [a];exact h
  rw [a];exact g.read 4

theorem Ready.generated (g : Ready x 0) (n : Nat) (j : Fin 3) :
    let k := 8*n+4+j.val
    recorded (run (run x (2260808*(n+1)))) (point j)=
      rule110 (sample x k) (sample x (k+1)) (sample x (k+2)) := by
  intro k
  rw [(g.occurs _).sees,←g.gate,g.read,
    show k+4=8*(n+1)+j.val by unfold k;omega,value,combine,lap]
  rw [expect,if_neg (show point j≠3 by unfold point;intro e;have := congrArg Fin.val e;simp at this;omega)]
  rfl

theorem outcome (r : Fin 3) (j : Fin 4) :
    expect (target (point r)) j=decide (j≠point r) ∧
    (probe j<pin (point r) → expect 0 j=expect (target (point r)) j) := by
  decide +revert +kernel

theorem Contact.original (g : Contact x) (j : Fin 4) :
    recorded (run x) j=decide (j≠3) :=
  (g.1.sees j).trans ((show ∀k : Fin 4,expect 0 k=decide (k≠3) by decide +kernel) j)

theorem Contact.intervention (g : Contact x) (r : Fin 3) (j : Fin 4) :
    recorded (changed x (point r)) j=decide (j≠point r) := by
  obtain ⟨a,b⟩ := outcome r j
  by_cases e : probe j<pin (point r)
  · rw [recorded,changed,if_pos (by unfold period;omega)]
    exact (g.1.sees j).trans ((b e).trans a)
  rw [recorded,g.future _ _ (by omega)]
  exact ((starts _).sees j).trans a

theorem Contact.answer (g : Contact x) (r : Fin 3) :
    let u := recorded (changed x (point r))
    u 3=rule110 (u 0) (u 1) (u 2) ∧ u 3≠recorded (run x) 3 := by
  dsimp only
  rw [g.intervention,g.intervention,g.intervention,g.intervention,g.original]
  decide +revert +kernel

theorem Contact.continues (g : Contact x) (r : Fin 4) (n : Nat) (l : 3≤n) :
    changed x r (stride*n) 7=value (target r) n := by
  have h : pin r≤56 := (show ∀j : Fin 4,pin j≤56 by decide +kernel) r
  rw [show stride*n=period*(23*n) by unfold period stride;omega,g.future _ _ (by omega),
    orbit,show period*(23*n)=stride*n by unfold period stride;omega]
  exact (starts _).read n

end Rule30.ForwardLoom.Skein

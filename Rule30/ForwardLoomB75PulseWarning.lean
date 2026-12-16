import Rule30.ForwardLoomB75PulseSeed

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)

set_option maxRecDepth 4096 in
theorem warns (P : Word) (j : Nat) (l : j<30) :
    High (Timing.warning P) j ↔ j%10=0 := by
  have cases10 (i : Nat) (e : i<10) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨
      i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  unfold High
  by_cases b : j<10
  · rcases cases10 _ b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact of_decide_eq_true rfl
  rw [show j=10+(j-10) by omega,DoubleRelay.Bobbin.Code.plus,Timing.warn10]
  generalize z : j-10=i
  have g : j-10<20 := by omega
  by_cases c : i<10
  · rcases cases10 _ c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact of_decide_eq_true rfl
  rw [show i=10+(i-10) by omega,DoubleRelay.Bobbin.Code.plus,Timing.singleton10]
  generalize e : i-10=r
  rcases cases10 r (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact of_decide_eq_true rfl

theorem warning (P : Word) (h : 0<P.length) :
    Serial (row origin) (Timing.warning P) := by
  intro j l
  have le : j<30 := Nat.lt_of_not_ge (fun u => l ((warn_ends h j).mpr u))
  rw [warns P j le,thirty j le]

theorem terminal (P w : Word) (j : Nat) (a : Approaches P w) (h : 0<P.length)
    (e : Ends (boundary P w) (j+30)) :
    Serial (row origin) (iterateSource CTS.next (boundary P w) j) := by
  rw [(a.thirty h j).mpr e]
  exact warning P h

theorem example_first : report (row origin) 7 ∧ ∀t<7,¬report (row origin) t := by
  constructor
  · rw [fresh.report]
    exact ⟨0,rfl,(thirty _ (by decide)).mpr rfl,(thirty _ (by decide)).mpr rfl,
      (thirty _ (by decide)).mpr rfl⟩
  intro t l e
  obtain ⟨_,g,_⟩ := (fresh.report t).mp e
  omega

def cancel (x : Row) : Row := fun i => if i=5 then false else x i

theorem erase {x : Row} (h : Ready x) (e : packet x=19) :
    Ready (cancel x) ∧ ¬pop (run (cancel x) 7) := by
  obtain ⟨a,b,c,d,_⟩ := (literal x).mp e
  have z : packet (cancel x)=3 := by
    simp [packet,cancel,a,b,c,d]
    rfl
  have r : Ready (cancel x) := by
    constructor
    · intro j
      rw [cancel,if_neg (by omega),h.1]
    rw [z]
    unfold admitted valid
    decide
  refine ⟨r,?_⟩
  rw [show 7=0+7 by decide,←r.packet]
  rw [run,z]
  decide

theorem diagnostic {x : Row} (h : Ready x) {t : Nat} (g : report x t) :
    ¬pop (run (cancel (run x (t+153))) 7) := by
  obtain ⟨j,u,_,_,e⟩ := (h.report t).mp g
  rw [show t+153=8*(j+20) by omega]
  exact (erase (h.laps _) e).2

end Rule30.ForwardLoom.B75.Pulse

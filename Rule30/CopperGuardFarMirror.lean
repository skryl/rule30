import Rule30.CopperGuardFar

/-! Reproduce a given movie on a finite patch with another
gate farther west, still waiting throughout that movie. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {x y z E : Row} {q a d i j : Int} {t k : Nat}

def span (t : Nat) := max 7 (11*(t/11)+4)
def Quiet (x : Row) (a : Int) (t : Nat) := Ready x a ∧ ∀j, 11*j≤t → ¬Low x a j

theorem slideQuiet (e : Quiet x a t) (d : Int) : Quiet (slide x (a-d)) d t := by
  have u := move (k:=t/11+1) (x:=x) (a:=a) ⟨e.1,fun j l => e.2 j (by omega)⟩ d
  exact ⟨u.1,fun j l => u.2 j (by omega)⟩

theorem preserve (h : Quiet x a t) (e : Same a (span t) x y) : Quiet y a t := by
  refine ⟨transfer e (by unfold span;omega) h.1,?_⟩
  intro j l v
  apply h.2 j l
  rw [Low,light_cone (y:=y) (fun i _ g => e i (by unfold span;omega))]
  exact v

theorem matchAt (e : Tail E x) (h : Quiet z a t) (w : d+↑(span t)≤i-↑t) :
    ∃y,Tail E y ∧ Quiet y d t ∧ View x y i t := by
  let y := fun j : Int => if j<i-↑t then slide z (a-d) j else x j
  have eq (j : Int) (l : i-↑t≤j) : x j=y j := by simp [y,show ¬ j<i-↑t by omega]
  refine ⟨y,sameEast e eq,preserve (slideQuiet h d) ?_,copied eq⟩
  intro j l
  simp only [y,if_pos (show j<i-↑t by omega)]

theorem mirror (e : Tail E x) (h : Quiet z a t) (q i : Int) :
    ∃y d,Input E q y d ∧ Quiet y d t ∧ View x y i t := by
  obtain ⟨d,u,v,w⟩ := place q (i-↑t-↑(span t))
  obtain ⟨y,f,p,r⟩ := matchAt (d:=d) (i:=i) e h (by omega)
  exact ⟨y,d,⟨p.1,u,v,f⟩,p,r⟩

end Rule30.Copper.GuardFar

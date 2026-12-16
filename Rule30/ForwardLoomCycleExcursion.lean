import Rule30.ForwardLoomCycleRead

/-! The head loses access to the stored bit throughout the west
and the first three cells. It receives the bit again at site one. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def left10 (d : Bool) (u : Rail) :=
  Recall.pre narrow (Recall.pre openUp (Recall.pre (returnTo d) u))
def left12 (d : Bool) (u : Rail) :=
  Recall.pre openUp (Recall.pre (returnTo d) u)

variable {p : Bool} {x : Nat} (h : low (home p) x) (d : Bool) (u : Rail)
include h

theorem shut :
    let X := Recall.line (returnPath d) u x
    ∃y,low (closed p) y ∧ run X 10=build (left10 d u) y := by
  have a := conceal p h
  refine ⟨_,a.2,?_⟩
  dsimp only
  rw [returnPath,combine,combine,combine]
  exact (a.1.done _).eq

theorem vacant :
    let X := Recall.line (returnPath d) u x
    ∃y,low (hollow p) y ∧ run X 12=build (left12 d u) y := by
  have a := Walk.join (conceal p) (cover p) h
  refine ⟨_,a.2,?_⟩
  dsimp only
  rw [returnPath,combine,combine]
  exact (a.1.done _).eq

theorem received :
    let X := Recall.line (returnPath d) u x
    east (run X 14)=[false,p,true,p] ∧ run X 15 1=p := by
  have a := reach p h
  let A := hide++narrow++openUp
  let v := Recall.pre (returnTo d) u
  have g : run (Recall.line (returnPath d) u x) 14=build v (Store.feed A x) := by
    rw [returnPath,combine]
    exact (a.1.done _).eq
  have r := returnValue a.2 v
  dsimp only
  rw [show 15=14+1 by decide,run_add,g]
  refine ⟨r,?_⟩
  simp only [east,List.cons.injEq,and_true] at r
  change localRule false (build v (Store.feed A x) 1) (build v (Store.feed A x) 2)=p
  rw [r.1,r.2.1]
  cases p <;> rfl

def Tour (X : Row) (p : Bool) :=
  east X=[false,p,false,true] ∧
  east (run X 10)=[false,true,false,!p] ∧
  east (run X 12)=[false,false,false,!p] ∧
  east (run X 14)=[false,p,true,p] ∧ run X 15 1=p

theorem tour : Tour (Recall.line (returnPath d) u x) p := by
  obtain ⟨s,g,a⟩ := shut h d u
  obtain ⟨t,k,b⟩ := vacant h d u
  refine ⟨homeValue h _,?_,?_,received h d u⟩
  · rw [a];exact closedValue g _
  rw [b];exact hollowValue k _

omit h in
private theorem hidden {v : Rail} {y z : Nat} {a b f : Bool}
    (g : east (build v y)=[false,f,false,a])
    (k : east (build v z)=[false,f,false,b]) :
    LeftOf (build v y) (build v z) 3 := by
  simp only [east,List.cons.injEq,and_true] at g k
  intro i l
  by_cases m : i≤0
  · rw [build,build,if_pos m,if_pos m]
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · exact g.1.trans k.1.symm
  · exact g.2.1.trans k.2.1.symm
  exact g.2.2.1.trans k.2.2.1.symm

theorem loss {y : Nat} (k : low (home (!p)) y) :
    let X := Recall.line (returnPath d) u x
    let Y := Recall.line (returnPath d) u y
    LeftOf (run X 10) (run Y 10) 3 ∧ run X 10 4≠run Y 10 4 ∧
    LeftOf (run X 12) (run Y 12) 3 ∧ run X 12 4≠run Y 12 4 ∧
    run X 15 1≠run Y 15 1 := by
  obtain ⟨s,g,a⟩ := shut h d u
  obtain ⟨t,r,b⟩ := vacant h d u
  obtain ⟨s',g',a'⟩ := shut k d u
  obtain ⟨t',r',b'⟩ := vacant k d u
  dsimp only
  rw [a,b,a',b',(received h d u).2,(received k d u).2]
  have f := closedValue g (left10 d u)
  have f' := closedValue g' (left10 d u)
  have l := hollowValue r (left12 d u)
  have l' := hollowValue r' (left12 d u)
  refine ⟨hidden f f',?_,hidden l l',?_,?_⟩
  · simp only [east,List.cons.injEq,and_true] at f f'
    rw [f.2.2.2,f'.2.2.2];simp
  · simp only [east,List.cons.injEq,and_true] at l l'
    rw [l.2.2.2,l'.2.2.2];simp
  simp

end Rule30.ForwardLoom.Cycle

import Rule30.TwoColumnTwin

/-! Exact delayed histories, including witnesses attaining the cutoff. -/
namespace Rule30.Two.Column.Path.Twin
open Reach
open Ray (Table Label State)
open Reach.First (atStep)
open Paths (history chosen)
variable {p : Table 1} {s : State 1} {h : Nat} {q r : Label 1}

theorem previous (v : ¬stopped p s) (a : atStep p (step p s) h) :
    atStep p s (h+1) := by
  refine ⟨a.1,?_⟩
  rintro (_|k) l
  · exact v
  exact a.2 k (by omega)

def xs (q r : Label 1) (h : Nat) : Paths.Path 1 :=
  List.replicate h (.decX,q)++[(.zeroX,r)]

def ys (q r : Label 1) (h : Nat) : Paths.Path 1 :=
  List.replicate h (.decY,q)++[(.zeroY,r)]

theorem runX (g : p q=.decX q r) (e : p r=.halt) (x y : Nat) :
    atStep p ⟨q,x,y⟩ (x+1) ∧ history p ⟨q,x,y⟩ (x+1)=xs q r x := by
  induction x with
  | zero =>
    refine ⟨previous (by simp [stopped,g]) ?_,by simp [xs,history,chosen,g]⟩
    simp [First.atStep,iterateSource,step,g,stopped,e]
  | succ x ih =>
    refine ⟨previous (by simp [stopped,g]) ?_,?_⟩
    · simpa [step,g] using ih.1
    rw [history]
    simp [chosen,step,g,ih.2,xs,List.replicate_succ]

theorem runY (g : p q=.decY q r) (e : p r=.halt) (x y : Nat) :
    atStep p ⟨q,x,y⟩ (y+1) ∧ history p ⟨q,x,y⟩ (y+1)=ys q r y := by
  induction y with
  | zero =>
    refine ⟨previous (by simp [stopped,g]) ?_,by simp [ys,history,chosen,g]⟩
    simp [First.atStep,iterateSource,step,g,stopped,e]
  | succ y ih =>
    refine ⟨previous (by simp [stopped,g]) ?_,?_⟩
    · simpa [step,g] using ih.1
    rw [history]
    simp [chosen,step,g,ih.2,ys,List.replicate_succ]

theorem exact_delay : atStep p s (h+2) ↔ exit p s (h+1) := by
  refine ⟨delayed,?_⟩
  rintro ⟨r,e,⟨g,x⟩|⟨g,y⟩⟩
  · rw [show h+2=s.x+1 by omega]
    exact (runX g e s.x s.y).1
  rw [show h+2=s.y+1 by omega]
  exact (runY g e s.x s.y).1

def other (q : Label 1) : Label 1 := if q=0 then 1 else 0
theorem different (q : Label 1) : other q≠q :=
  (by decide : ∀ v : Fin 2, other v≠v) q

theorem sharp (q : Label 1) (b k : Nat) (v : 0<b) :
    complete q b k ↔ b<k := by
  constructor
  · intro a
    let u : Table 1 := fun i => if i=q then .decX q (other q) else .halt
    have e := (runX (p:=u) (q:=q) (r:=other q) (by simp [u]) (by simp [u,different])
      (b-1) 0).1
    have := a u ⟨q,b-1,0⟩ rfl ⟨by simp;omega,v⟩ _ e
    omega
  intro l p s f c h a
  have := cutoff q b p s f c h a
  omega

end Rule30.Two.Column.Path.Twin

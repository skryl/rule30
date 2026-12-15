import Rule30.WatchHeadBoundary
import Rule30.Ruler

/-!
A blank interval can be tested by a pair at two stationary sites.
When silence lasts d ticks, the two next samples are the original
outside bits. No assumption about any more distant cells is needed.
-/
namespace Rule30.StationGap
open Ruler (frame)

def Gap (x : Row) (j : Int) (n : Nat) :=
  ∀ i, j-↑n≤i → i<j+↑n → x i=false

def Quiet (x : Row) (j : Int) (n : Nat) :=
  ∀ t<n, run x t (j-1)=false ∧ run x t j=false

def Ring (x : Row) (j : Int) (n : Nat) :=
  Quiet x j n ∧ run x n j=true

variable {x : Row} {j : Int} {n : Nat}

/-- Sites j−1 and j are the left and right receivers. -/
theorem Gap.edges (h : Gap x j n) :
    run x n (j-1)=x (j-1-↑n) ∧ run x n j=x (j+↑n) := by
  by_cases z : n=0
  · subst n
    simp [run]
  have l := HeadBoundary.clear (j:=j-1-↑n) (x:=x) (t:=n)
    (by omega) (fun i a b => h i (by omega) (by omega))
  have r := HeadBoundary.clear (j:=j-↑n) (x:=x) (t:=n)
    (by omega) (fun i a b => h i (by omega) (by omega))
  rw [Int.sub_add_cancel,h (j-1-↑n+2*↑n) (by omega) (by omega),Bool.xor_false] at l
  rw [Int.sub_add_cancel,h (j-↑n) (by omega) (by omega),Bool.false_xor,
    show j-↑n+2*↑n=j+↑n by omega] at r
  exact ⟨l,r⟩

theorem blank : Quiet x j n ↔ Gap x j n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by omega,fun _ _ _ => by omega⟩
  | succ n ih =>
    constructor
    · intro q
      have g := ih.mp (fun t ht => q t (by omega))
      obtain ⟨a,b⟩ := q n (by omega)
      rw [g.edges.1] at a
      rw [g.edges.2] at b
      intro i lo hi
      by_cases l : i=j-1-↑n
      · rw [l,a]
      by_cases r : i=j+↑n
      · rw [r,b]
      exact g i (by omega) (by omega)
    intro h t lt
    by_cases early : t<n
    · exact ih.mpr (fun i a b => h i (by omega) (by omega)) t early
    have e : Gap x j n := fun i a b => h i (by omega) (by omega)
    rw [show t=n by omega,e.edges.1,e.edges.2]
    exact ⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩

theorem report : Ring x j n ↔ Gap x j n ∧ x (j+↑n)=true := by
  rw [Ring,blank]
  exact and_congr_right fun h => by rw [h.edges.2]

theorem physical (x : Row) (t n : Nat) (r : Int) :
    Ring (run x t) (r+↑t-↑n) n ↔
      (∀ i, r-2*↑n≤i → i<r → frame x t i=false) ∧ frame x t r=true := by
  rw [report,Int.sub_add_cancel]
  apply and_congr_left
  intro _
  constructor
  · intro g i lo hi
    exact g (i+↑t) (by omega) (by omega)
  intro g i lo hi
  have e := g (i-↑t) (by omega) (by omega)
  rwa [frame,Int.sub_add_cancel] at e

end Rule30.StationGap

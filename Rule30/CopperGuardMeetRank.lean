import Rule30.CopperGuardMeetGap

/-!
A common physical tap above which the initial rows agree forces a
common command number. The two executions may have different lower
material, program tables and calibration ages.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

theorem transfer {x y : Row} {r : Int} {t : Nat} (a : Rightmost (frame x t) x r)
    (h : ∀ i>r, y i=x i) : Rightmost (frame y t) y r := by
  have z (i : Int) (l : i>r) : frame y t i=frame x t i :=
    Ruler.same (a:=i) (fun j e => h j (by omega)) _ _ (Int.le_refl _)
  refine ⟨?_,fun i l => (z i l).trans ((a.2 _ l).trans (h i l).symm)⟩
  by_cases e : y r=x r
  · have v (i : Int) (l : r≤i) : y i=x i := by
      by_cases p : i=r
      · rw [p];exact e
      exact h i (by omega)
    rw [Ruler.same v t r (Int.le_refl _),e]
    exact a.1
  have f := (Ruler.front (show Rightmost y x r from ⟨e,h⟩) t).1
  rw [Bool.eq_not_of_ne f,Bool.eq_not_of_ne a.1,Bool.not_not]
  exact Ne.symm e

theorem sameRank {c d : Clock} {j k : Nat} (e : c.P=d.P) (p : c.tap j=d.tap k)
    (s : ∀ i>c.tap j, c.x i=d.x i) : j=k := by
  have a := c.change j
  rw [Clock.row,e] at a
  have h : d.tap j=c.tap j := (d.change j).unique (transfer a (fun i l => (s i l).symm))
  have z := h.trans p
  rcases Nat.lt_trichotomy j k with u|u|u
  · have := d.decreasing u;omega
  · exact u
  have := d.decreasing u;omega

structure Meeting (p : CTS.Program) (c : Clock) (u : Word) (j T : Nat) (R : Int) : Prop where
  aligned : c.E=age 0 u
  visit : live p u j
  generated : u.length≤j
  date : c.P*elapsed p u j=T
  site : c.tap (j+1)+↑T=R

variable {p q : CTS.Program} {c d : Clock} {u v : Word} {j k T : Nat} {R : Int}

theorem lock (a : Meeting p c u j T R) (b : Meeting q d v k T R)
    (r : c.P=d.P) (s : ∀ i>R-↑T, c.x i=d.x i) :
    j=k ∧ elapsed p u j=elapsed q v k := by
  have g := a.site
  have h := b.site
  have z := sameRank (j:=j+1) (k:=k+1) r (by omega) (fun i l => s i (by omega))
  refine ⟨by omega,Nat.eq_of_mul_eq_mul_left c.positive ?_⟩
  rw [a.date,r,b.date]

theorem alternatives (a : Meeting p c u j T R) (b : Meeting q d v k T R)
    (r : c.P=d.P) (s : ∀ i>R-↑T, c.x i=d.x i) (l : u.length≤v.length) :
    (u=v ∧ (state p u j).tape=(state q v k).tape) ∨
      (u.length<k ∧ v.length=k ∧ v=extension u k ∧
        Queue.Binary.body (state q v k).tape=Queue.Binary.body (state p u j).tape+1) := by
  obtain ⟨rfl,t⟩ := lock a b r s
  have f := (Queue.Binary.reaches a.aligned a.visit).2.1
  have g := (Queue.Binary.reaches b.aligned b.visit).2.1
  rw [a.aligned,t] at f
  rw [b.aligned] at g
  exact possibilities l b.generated f g

theorem equalWidth (a : Meeting p c u j T R) (b : Meeting q d v k T R)
    (r : c.P=d.P) (s : ∀ i>R-↑T, c.x i=d.x i) (l : u.length=v.length) : u=v := by
  rcases alternatives a b r s (Nat.le_of_eq l) with h|⟨m,n,_⟩
  · exact h.1
  omega

theorem actual (b : Bool) : Meeting program (sender b) (input b) 3 444 31 :=
  ⟨rfl,lives _ _ (Or.inr (by decide)),by cases b <;> decide,meet b,by rw [tap];exact position⟩

end Rule30.Copper.GuardMeet

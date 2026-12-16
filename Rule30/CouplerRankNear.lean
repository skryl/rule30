import Rule30.CouplerRankParity
import Rule30.CouplerRankSwitch

/-! Whether the next rank is one or two cells away is common to
all rows sharing the suffix strictly above an even-period head.
The statement first treats raw rows and then physical clocks. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardMeet (transfer)

variable {x y : Row} {d r : Int} {T : Nat}

private theorem aligned (a : Rightmost (frame x T) x d)
    (h : ∀i>d, y i=x i) :
    ∃m, ∀i≥d, y i=frame x m i := by
  by_cases e : y d=x d
  · refine ⟨0,fun i l => ?_⟩
    rw [Ruler.origin]
    by_cases s : i=d
    · rw [s];exact e
    exact h i (by omega)
  refine ⟨T,fun i l => ?_⟩
  by_cases s : i=d
  · rw [s,Bool.eq_not_of_ne e,Bool.eq_not_of_ne a.1]
  exact (h i (by omega)).trans (a.2 i (by omega)).symm

private theorem after (a : Rightmost (frame x T) x d) (m : Nat) :
    Rightmost (frame (frame x m) T) (frame x m) d := by
  rw [←Ruler.add,Nat.add_comm m T,Ruler.add]
  exact Ruler.front a m

theorem nearby (a : Rightmost (frame x T) x d)
    (b : Rightmost (frame x (T+T)) x r) (l : d-2≤r) (t : T%2=0)
    (h : ∀i>d, y i=x i) : Rightmost (frame y (T+T)) y r := by
  obtain ⟨m,e⟩ := aligned a h
  by_cases z : r=d-2
  · subst r
    by_cases k : y (d-1)=frame x m (d-1)
    · apply transfer (after b m)
      intro i w
      by_cases v : i=d-1
      · rw [v];exact k
      exact e _ (by omega)
    exact nextBelow (after a m) ⟨k,fun i w => e _ (by omega)⟩ t (after b m)
  exact transfer (after b m) (fun i w => e i (by omega))

variable {c f : Clock} {j : Nat}

private theorem doubled (c : Clock) (j : Nat) :
    Rightmost (frame c.x (c.P*2^j+c.P*2^j)) c.x (c.tap (j+1)) := by
  have g := c.change (j+1)
  rw [Clock.row,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at g
  exact g

theorem stable (w : c.P=f.P) (t : (c.P*2^j)%2=0)
    (h : ∀i>c.tap j, f.x i=c.x i) (l : c.tap j-2≤c.tap (j+1)) :
    f.tap j=c.tap j ∧ f.tap (j+1)=c.tap (j+1) := by
  have a := c.change j
  rw [Clock.row] at a
  have b := nearby a (doubled c j) l t h
  have m := f.change j
  have g := doubled f j
  rw [Clock.row,←w] at m
  rw [←w] at g
  exact ⟨m.unique (transfer a h),g.unique b⟩


private theorem quadrupled (c : Clock) (j : Nat) :
    let U := c.P*2^j+c.P*2^j
    Rightmost (frame c.x (U+U)) c.x (c.tap (j+2)) := by
  have g := doubled c (j+1)
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at g
  exact g

private theorem consecutive (w : c.P=f.P) (t : (c.P*2^j)%2=0)
    (h : ∀i>c.tap j, f.x i=c.x i) (l : c.tap (j+1)=c.tap j-1)
    (r : c.tap (j+2)=c.tap j-2) :
    f.tap (j+2)=c.tap (j+2) := by
  have a := c.change j
  rw [Clock.row] at a
  obtain ⟨s,z⟩ := aligned a h
  have q := nearby (after (doubled c j) s) (after (quadrupled c j) s) (by omega)
    (by omega) (fun i g => z i (by omega))
  have b := quadrupled f j
  dsimp only at b
  rw [←w] at b
  exact b.unique q

private theorem even (c : Clock) (j : Nat) : (c.P*2^(j+1))%2=0 := by
  rw [Nat.pow_succ,←Nat.mul_assoc]
  omega

theorem keepSecond (w : c.P=f.P) (h : ∀i>c.tap (j+1), f.x i=c.x i)
    (p : second c j) : second f j := by
  unfold second at *
  have q := stable w (even c j) h (show c.tap (j+1)-2≤c.tap (j+2) by omega)
  rw [q.1,q.2,p]

theorem keepThird (w : c.P=f.P) (h : ∀i>c.tap (j+1), f.x i=c.x i)
    (p : third c j) : third f j := by
  obtain ⟨l,r⟩ := p
  have q := stable w (even c j) h (show c.tap (j+1)-2≤c.tap (j+2) by omega)
  have a : f.tap (j+3)=c.tap (j+3) := consecutive w (even c j) h l r
  unfold third
  rw [q.1,q.2,a]
  exact ⟨l,r⟩

theorem common (w : c.P=f.P) (h : ∀i>c.tap (j+1), f.x i=c.x i) :
    (second c j ↔ second f j) ∧ (third c j ↔ third f j) := by
  have e : f.tap (j+1)=c.tap (j+1) := by
    have a := c.change (j+1)
    rw [Clock.row,w] at a
    exact (f.change _).unique (transfer a h)
  have v : ∀i>f.tap (j+1), c.x i=f.x i := fun i l => (h i (by omega)).symm
  exact ⟨⟨keepSecond w h,keepSecond w.symm v⟩,⟨keepThird w h,keepThird w.symm v⟩⟩

end Rule30.Coupler.Rank

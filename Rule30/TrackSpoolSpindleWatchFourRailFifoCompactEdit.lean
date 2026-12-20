import Rule30.TrackSpoolSpindleWatchFourRailFifoCompact

/-!
Any generated 01 can be changed to 00 at any of its transport
boundaries. After the remaining delay the changed second bit becomes
the head. At the next read the tape empties permanently.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
set_option maxHeartbeats 7500000
set_option maxRecDepth 8500

def orbit (q : Q) : Nat → Q
  | 0 => q
  | k+1 => update (orbit q k)
def code (b : Bool) : Q := if b then 4 else 3

theorem alternate (r : Nat) : orbit 2 (2*r)=2 ∧ orbit 2 (2*r+1)=4 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    have g : orbit 2 (2*(r+1))=2 := by
      rw [show 2*(r+1)=2*r+1+1 by omega,orbit,ih.2]
      rfl
    rw [orbit,g]
    exact ⟨rfl,rfl⟩

theorem physical (k : Nat) : tape (orbit 2 k)=(source two [true] k).tape := by
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
  · rw [h,(alternates _).1,(alternate _).1]
    rfl
  rw [h,(alternates _).2,(alternate _).2]
  rfl

theorem written (r : Nat) : orbit 4 (2*r)=4 ∧ orbit 4 (2*r+1)=2 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    have g : orbit 4 (2*(r+1))=4 := by
      rw [show 2*(r+1)=2*r+1+1 by omega,orbit,ih.2]
      rfl
    rw [orbit,g]
    exact ⟨rfl,rfl⟩

theorem loss (k : Nat) : orbit 3 k=after k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit,ih]
    cases k with
    | zero => rfl
    | succ k => cases k <;> simp [after] <;> rfl

theorem silent (b : Bool) (k : Nat) : tape (orbit (code b) k)=[] ↔ b=false ∧ 2≤k := by
  cases b
  · rw [show code false=3 by rfl,loss]
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => exact iff_of_true rfl ⟨rfl,by omega⟩
  rw [show code true=4 by rfl]
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
  · rw [h,(written _).1]
    simp [tape]
  rw [h,(written _).2]
  simp [tape]

variable {x : Row} {j : Int} {n i : Nat} {q : Q}

theorem Live.run (h : Live x j n 0 q) (k : Nat) :
    Live (frame x (duration n*k)) (j-↑(shift n*k:Nat)) n 0 (orbit q k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,orbit]
    exact h
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,Nat.mul_succ,Int.natCast_add,←Int.sub_sub,orbit]
    exact ih.next

theorem Live.pass (h : Live x j n 0 q) (k i : Nat) (l : i≤n) :
    Live (frame x (duration n*k+14*i)) (j-↑(shift n*k:Nat)-↑(24*i:Nat)) n i (orbit q k) := by
  have g := (h.run k).hold i (by omega)
  rw [Nat.zero_add] at g
  rw [Ruler.add]
  exact g

theorem Live.patch (h : Live x j n i 4) :
    Live (change x j) j n i 3 := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := edit h.1
  refine ⟨g,?_⟩
  intro r
  rw [change,HiddenTile.Cascade.set,if_neg (by omega),h.2]

theorem Live.resume {b : Bool} (h : Live x j n i (code b)) (l : i≤n) (k : Nat) :
    let z := frame x (14*(n-i)+34+duration n*k)
    let r := j-↑(24*(n-i):Nat)-55-↑(shift n*k:Nat)
    Live z r n 0 (orbit (code b) (k+1)) ∧ (empty z r ↔ b=false ∧ 1≤k) := by
  have s := h.hold (n-i) (by omega)
  rw [Nat.add_sub_of_le l] at s
  have g := s.step.2.run k
  have a : orbit (update (code b)) k=orbit (code b) (k+1) := by
    clear g
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit,ih];rfl
  rw [a] at g
  dsimp only
  rw [Ruler.add,Ruler.add x]
  refine ⟨g,g.1.read.2.2.2.trans ?_⟩
  rw [silent,show 2≤k+1 ↔ 1≤k by omega]

theorem Live.reread (h : Live x j n i 4) (l : i≤n) :
    x (j+13)=true ∧ change x j (j+13)=false ∧ (∀u,u≠j+13 → change x j u=x u) ∧
    (∀k, let t := 14*(n-i)+34+duration n*k
         let r := j-↑(24*(n-i):Nat)-55-↑(shift n*k:Nat)
         Live (frame x t) r n 0 (orbit 4 (k+1)) ∧ ¬empty (frame x t) r ∧
         Live (frame (change x j) t) r n 0 (after (k+1)) ∧
         (empty (frame (change x j) t) r ↔ 1≤k)) := by
  obtain ⟨_,a,_,_,b,_,g,_⟩ := edit h.1
  refine ⟨a,b,g,?_⟩
  intro k
  obtain ⟨u,v⟩ := Live.resume (b:=true) h l k
  obtain ⟨s,t⟩ := Live.resume (b:=false) h.patch l k
  rw [show code false=3 by rfl,loss] at s
  exact ⟨u,fun e => Bool.noConfusion (v.mp e).1,s,t.trans (and_iff_right rfl)⟩

theorem generate (n r i : Nat) (l : i≤n) :
    let t := duration n*(2*r+1)+14*i
    let j : Int := 0-↑(shift n*(2*r+1):Nat)-↑(24*i:Nat)
    Live (frame (seed n 2) t) j n i 4 := by
  have g := (loaded n 2).pass (2*r+1) i l
  rw [(alternate _).2] at g
  exact g

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact

import Rule30.BobbinLogicQuotientCost
import Rule30.BobbinLogicReelVeto

/-! A diagnostic on a generated bank. Removing one generated high
changes the next addressed command exactly for the selected bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open HiddenTile.Ivy.Fifo (line Word)
open Reel (ticks)
set_option Elab.async false

def inc (f : Words) (i j : Digit) := if j=i then f j+1 else f j

private def Cut (r : Digit) (u v : Tape) := ∃a b,u=a ++ r::b ∧ v=a ++ b

private theorem Cut.left {r : Digit} {u v : Tape} (h : Cut r u v) (z : Tape) :
    Cut r (z++u) (z++v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨z++a,b,by rw [List.append_assoc],by rw [List.append_assoc]⟩

private theorem Cut.right {r : Digit} {u v : Tape} (h : Cut r u v) (z : Tape) :
    Cut r (u++z) (v++z) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a,b++z,by simp only [List.append_assoc,List.cons_append],by rw [List.append_assoc]⟩

private theorem pulse (r : Digit) (m : Nat) : Cut r (ticks r (m+1)) (ticks r m) :=
  ⟨[],ticks r m,rfl,rfl⟩

private theorem extra (f : Words) (o i : Digit) :
    layout o (inc f i)=inc (layout o f) (address o i) := by
  have h (a b c : Digit) : address a b=c ↔ b=address a c := by decide +revert
  funext j
  simp only [layout,inc,h o j i]
  split <;> omega

private theorem rowCut (q j : Digit) (g : Words) :
    Cut (q+2+j) (row q (inc g j)) (row q g) := by
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +revert
  rcases e with rfl|rfl|rfl|rfl|rfl
  · rw [show q+2+0=q+2 by decide +revert]
    exact ((((pulse (q+2) (g 0)).right (ticks (q+3) (g 1))).right
      (ticks (q+4) (g 2))).right (ticks q (g 3))).right (ticks (q+1) (g 4))
  · rw [show q+2+1=q+3 by decide +revert]
    exact ((((pulse (q+3) (g 1)).left (ticks (q+2) (g 0))).right
      (ticks (q+4) (g 2))).right (ticks q (g 3))).right (ticks (q+1) (g 4))
  · rw [show q+2+2=q+4 by decide +revert]
    exact (((pulse (q+4) (g 2)).left (ticks (q+2) (g 0) ++ ticks (q+3) (g 1))).right
      (ticks q (g 3))).right (ticks (q+1) (g 4))
  · rw [show q+2+3=q by decide +revert]
    exact ((pulse q (g 3)).left
      (ticks (q+2) (g 0) ++ ticks (q+3) (g 1) ++ ticks (q+4) (g 2))).right
        (ticks (q+1) (g 4))
  · rw [show q+2+4=q+1 by decide +revert]
    exact (pulse (q+1) (g 4)).left (ticks (q+2) (g 0) ++ ticks (q+3) (g 1) ++
      ticks (q+4) (g 2) ++ ticks q (g 3))

def fired (k n : Nat) (f : Words) := turn (poised k n f)
def pulsePhase (k n : Nat) (i : Digit) := select k n + 2 + address (origin k) i

theorem selected_iff (k n : Nat) (i : Digit) : pulsePhase k n i=3 ↔ i=phase n := by
  have h (o d j : Digit) : o+d+2+address o j=3 ↔ j=d := by decide +revert
  exact h _ _ _

theorem changed_iff (n : Nat) (f : Words) (i : Digit) :
    phase (inc f i (phase n)) ≠ phase (f (phase n)) ↔ i=phase n := by
  have h (d : Digit) : d+1 ≠ d := by decide +revert
  rw [inc]
  split
  · rw [phase.add];exact iff_of_true (h _) (by exact Eq.symm ‹_›)
  · exact iff_of_false (by simp) (fun e => ‹phase n ≠ i› e.symm)

theorem generated (k n : Nat) (f : Words) :
    Spool.tape (program k (5^k*n) f) (9*k+10)=fired k n f := by
  rw [raw,show 9*k+10=9*k+9+1 by omega,turns,generate]; rfl

theorem diagnostic (k n : Nat) (f : Words) (i : Digit) :
    let x := program k (5^k*n) (inc f i)
    let t := stamp x (2+(9*k+10))
    ∃a b, line source x t=a ++ true::b ∧ phase (t+a.length)=pulsePhase k n i ∧
      line source (Reel.rerun t a b) t=a ++ false::b ∧
      (Fifo.read x (Spool.onwards x t 2)).ones.head?=some (phase (inc f i (phase n))) ∧
      (Fifo.read (Reel.rerun t a b) (Spool.onwards (Reel.rerun t a b) t 2)).ones.head?=
        some (phase (f (phase n))) := by
  let x := program k (5^k*n) (inc f i)
  let t := stamp x (2+(9*k+10))
  let q := select k n
  have a (g : Words) : fired k n g = ⟨q,[4] ++ (output n).ones ++ row q (layout (origin k) g)⟩ := by
    rw [fired,routeData,result,print];rfl
  have c : Cut (pulsePhase k n i) (fired k n (inc f i)).ones (fired k n f).ones := by
    rw [a,a,extra]
    exact (rowCut q _ _).left ([4] ++ (output n).ones)
  obtain ⟨l,r,p,b⟩ := c
  have g : Fifo.read x t=fired k n (inc f i) := generated _ _ _
  have h : scan (phase t) (line source x t) = ⟨q,l ++ pulsePhase k n i::r⟩ := by
    rw [←Fifo.read,g,←p,a]
  obtain ⟨u,v,z,_,s,e⟩ := Reel.clear h
  have d : scan (phase t) (u ++ false::v) = fired k n f := by rw [e,←b,a]
  have j := Spool.restart (u ++ false::v) t 2
  refine ⟨u,v,z,s,j.1,?_,?_⟩
  · change (Fifo.read x (Spool.onwards x t 2)).ones.head?=_
    rw [show Fifo.read x (Spool.onwards x t 2)=turns (Fifo.read x t) 2 by
      rw [Spool.onwards,Spool.onwards,Spool.onwards,generation,generation];rfl,g]
    exact actOn _ _ _
  · dsimp only [Reel.rerun]
    rw [j.2,d]
    exact actOn _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient

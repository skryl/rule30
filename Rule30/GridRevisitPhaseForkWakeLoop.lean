import Rule30.GridRevisitPhaseForkWake

/-!
Every pass has the same timing and low word for both values. A new
live cell in the wake of that pulse carries the data on each pass.
A diagnostic update to any one of those cells is retained indefinitely.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Relay (put)
open Fetch (Idle Signal)

def Stream (x : Row) (j : Int) (p : Nat) :=
  ∀n : Nat,Block x (j-5111*↑n) (p+31*n)
def Ready (x : Row) (j : Int) (d : Bool) :=
  Live x j d ∧ Stream x (j-1850) 39

variable {x y : Row} {j : Int} {p q t : Nat} {d : Bool}

theorem Block.wait (h : Block x j p) (u : Idle x j p t) :
    Block (frame x t) j (p+t) ∧ Idle x (j-5111) (p+31) t := by
  have v : Idle x (j-3261) (p+10) t := h.1.quiet u
  rw [Block,show p+t+10=p+10+t by omega]
  refine ⟨⟨h.1.wait u,h.2.wait v⟩,?_⟩
  rw [show j-5111=j-3261-1850 by omega]
  exact h.2.quiet v

theorem Stream.chain (h : Stream x j p) (a : Idle x j p t) (n : Nat) :
    Idle x (j-5111*↑n) (p+31*n) t := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [show j-5111*↑(n+1:Nat)=j-5111*↑n-5111 by omega,
      show p+31*(n+1)=p+31*n+31 by omega]
    exact ((h n).wait ih).2

theorem Stream.wait (h : Stream x j p) (a : Idle x j p t) (l : (p+t)%34=q%34) :
    Stream (frame x t) j q := by
  intro n
  have v := ((h n).wait (h.chain a n)).1
  exact ⟨v.1.rephase (by omega),v.2.rephase (by omega)⟩

theorem Stream.more (h : Stream x j p) : Stream x (j-5111) (p+31) := by
  intro n
  rw [show j-5111-5111*↑n=j-5111*↑(n+1:Nat) by omega,
    show p+31+31*n=p+31*(n+1) by omega]
  exact h _

theorem Stream.congr (h : Stream x j p) (l : ∀i<j,x i=y i) : Stream y j p := by
  intro n
  exact ⟨(h n).1.congr (fun i m => l _ (by omega)),
    (h n).2.congr (fun i m => l _ (by omega))⟩

theorem Stream.port (h : Stream x j p) (a : Signal x j p t d) (n : Nat) :
    Signal x (j-5111*↑n) (p+31*n) (t+3845*n) d := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [show j-5111*↑(n+1:Nat)=j-5111*↑n-5111 by omega,
      show p+31*(n+1)=p+31*n+31 by omega,
      show t+3845*(n+1)=t+3845*n+3845 by omega]
    exact (h n).pass ih

theorem Stream.enter (h : Stream x j p) (a : Signal x j p t d) :
    Ready (frame x (t+2438)) (j-3261) d := by
  have z : Block x j p := by simpa using h 0
  obtain ⟨w,v⟩ := z.enter a
  have s : Idle x (j-3261-1850) (p+31) (t+2438) := z.2.quiet v.1
  unfold Ready
  rw [show j-3261-1850=j-5111 by omega] at s ⊢
  exact ⟨w,h.more.wait s (by have := a.phase;omega)⟩

theorem Ready.write (h : Ready x j d) (b : Bool) :
    Signal (put x (j+33) b) (j-1850) 39 1407 b ∧ Stream (put x (j+33) b) (j-1850) 39 := by
  refine ⟨h.1.write b,h.2.congr ?_⟩
  intro i l
  rw [put,if_neg (by omega)]

theorem Ready.return_after_write (h : Ready x j d) (b : Bool) (n : Nat) :
    Ready (frame (put x (j+33) b) (3845*(n+1))) (j-5111*↑(n+1:Nat)) b := by
  obtain ⟨v,s⟩ := h.write b
  have u := s.port v n
  have more : Stream (put x (j+33) b) (j-1850-5111*↑n) (39+31*n) := by
    intro i
    rw [show j-1850-5111*↑n-5111*↑i=j-1850-5111*↑(n+i:Nat) by omega,
      show 39+31*n+31*i=39+31*(n+i) by omega]
    exact s _
  have z := more.enter u
  rwa [show j-1850-5111*↑n-3261=j-5111*↑(n+1:Nat) by omega,
    show 1407+3845*n+2438=3845*(n+1) by omega] at z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake

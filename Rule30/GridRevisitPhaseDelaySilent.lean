import Rule30.GridRevisitPhaseDelayWave

/-!
If the incoming border stays idle forever, the two markers are
absent at the fixed detector on every tick. No finite cutoff is
assumed in this direction.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open Ruler (frame)
open Unary (Ahead Read Program)
open Scan (Mark)

def Dormant (x : Row) (j : Int) (v : Program) :=
  Ahead x j 18 v ∧ ∀t, Border (frame x t) j (18+t)

def Sleep (x : Row) (j : Int) := Dormant x j loop

variable {v : Program} {x : Row} {j : Int} {p : Nat}

theorem port (h : Ahead x j p v) (m : Nat) : Read x (j-4983*↑m) (p+32*m) := by
  cases m with
  | zero => simpa using h.1
  | succ n =>
    rw [show j-4983*↑(n+1:Nat)=j-1194-4983*↑n-3789 by omega,
      show p+32*(n+1)=p+13+32*n+19 by omega]
    exact (h.2 n).2

theorem Dormant.cell (h : Dormant x j v) (t b : Nat) (l : b<17) :
    run x t (j-175+↑b)=Scan.dark v t b := by
  let m := (t+174-b)/4983
  let c := (t+174-b)%4983
  have e : t+174=4983*m+c+b := by unfold m c;omega
  have ec : c<4983 := by unfold c;omega
  have g := h.1.wait (t:=t) (fun i _ => h.2 i)
  change _=if c<1194 then (body true (18+32*m+t)).testBit (1193-c)
    else (Unary.body (v m) (18+32*m+t+13)).testBit (4982-c)
  split
  · have y := port g m (1193-c) (by omega)
    rw [frame,show j-4983*↑m-1194+↑(1193-c:Nat)+↑t=j-175+↑b by omega,
      show 18+t+32*m=18+32*m+t by omega] at y
    exact y
  have y := (g.2 m).1 (4982-c) (by omega)
  rw [frame,show j-1194-4983*↑m-3789+↑(4982-c:Nat)+↑t=j-175+↑b by omega,
    show 18+t+13+32*m=18+32*m+t+13 by omega] at y
  exact y

theorem Dormant.never (h : Dormant x j v) (t : Nat) (d : Bool) : ¬Mark (run x t) (j-175) d := by
  obtain ⟨i,l,e⟩ := Scan.mismatch v t d
  exact fun g => e ((h.cell t i l).symm.trans (g i l))

theorem Sleep.never (h : Sleep x j) (t : Nat) (d : Bool) : ¬Mark (run x t) (j-175) d :=
  Dormant.never h t d

end Rule30.Grid.Revisit.PhaseCounter.Delay

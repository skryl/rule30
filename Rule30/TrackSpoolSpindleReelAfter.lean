import Rule30.TrackSpoolSpindleReelRun

/-!
Append the new instruction list to the exact eight-rule command.
The complete old lane, its high-phase payload, and all rereads are
on a single orbit. The continuation stock depends on the program
and lane role, with a single input byte at the eastern end.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter mode select)
open Burst (Symbol odd)
open Ruler (frame)
set_option maxHeartbeats 3500000

def codes (P : Word) (i k n : Nat) (u : List Op) :=
  Burst.codes P i k n++program (decide (2^(k+n)∣i)) u

def Lane (x : Row) (j : Int) (P : Word) (i k n : Nat) (b : Bool) (u : List Op) :=
  Letter x j (select i k b) ∧ StripPlan.Ready x j (codes P i k n u)

def advance (n r : Nat) := 14*n+date r
def start (j : Int) (n r : Nat) := line (axis j n) r

theorem size (P : Word) (i k n : Nat) (u : List Op) :
    StripPlan.width (codes P i k n u)=24*n+39*(P.length+1)+39*u.length := by
  rw [codes,StripPlan.width_append,Burst.size,length]

theorem tail (P : Word) (i k n : Nat) (u : List Op) :
    codes P i k (n+1) u=Burst.low (mode i k)::codes P i (k+1) n u := by
  rw [codes,codes,Burst.tail,List.cons_append,show k+(n+1)=k+1+n by omega]

variable {x : Row} {j : Int} {a : Symbol} {P v : Word} {k n i : Nat}
  {b keep : Bool} {u : List Op} {ps : List Part}

theorem Lane.original (h : Lane x j P i k n b u) : Burst.Lane x j P i k n b :=
  ⟨h.1,StripPlan.Ready.take h.2⟩

theorem Lane.step (h : Lane x j P i k (n+1) b u) :
    Lane (frame x 14) (j-24) P i (k+1) n b u := by
  refine ⟨h.original.step.2.1,?_⟩
  have s := h.2
  rw [tail] at s
  exact s.again (by intro r l;change r+24<2*14 at l;exact h.1.clear r (by omega))

theorem Lane.run (h : Lane x j P i 0 n b u) (l : k≤n) :
    Lane (frame x (14*k)) (axis j k) P i k (n-k) b u := by
  induction k with
  | zero => simpa [axis,Ruler.origin] using h
  | succ k ih =>
    have s := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at s
    rw [Nat.mul_succ,Ruler.add,show axis j (k+1)=axis j k-24 by unfold axis;omega]
    exact s.step

theorem Lane.header (h : Lane x j P i 0 n b u) :
    Letter (frame x (14*n)) (axis j n) (select i n b) ∧
    StripPlan.Ready (frame x (14*n)) (axis j n)
      (Burst.program (select i n b).isSome (odd i n) P++program (select i n b).isSome u) := by
  have z := h.run (Nat.le_refl n)
  rw [Nat.sub_self,Lane,codes,Burst.codes,Nat.add_zero,Pass.schedule,
    List.map_nil,List.nil_append] at z
  rw [show (select i n b).isSome=decide (2^n∣i) by
    by_cases g : 2^n∣i <;> simp [select,g]]
  exact z

theorem body (h : Letter x j (a.map Bool.not))
    (s : StripPlan.Ready x j (Burst.body a.isSome keep P++ps)) :
    Letter (frame x (date P.length)) (line j P.length) (a.map Bool.not) ∧
    StripPlan.Ready (frame x (date P.length)) (line j P.length) ps := by
  induction P generalizing x j with
  | nil =>
    simp only [Burst.body,List.nil_append] at s
    simpa [date,line,Ruler.origin] using And.intro h s
  | cons c cs ih =>
    rw [Burst.body,List.append_assoc] at s
    obtain ⟨_,_,e,f⟩ := Burst.runPart (a:=a) (c:=some c) h s
    rw [List.length_cons,show date (cs.length+1)=24+date cs.length by unfold date;omega,
      Ruler.add,next]
    exact ih e f

theorem high (h : Letter x j a)
    (s : StripPlan.Ready x j (Burst.program a.isSome keep P++program a.isSome u)) :
    Loaded (frame x (date (P.length+1))) (line j (P.length+1)) a u := by
  rw [Burst.program,List.append_assoc] at s
  obtain ⟨_,_,e,f⟩ := Burst.runPart (a:=a) (c:=none) h s
  rw [show date (P.length+1)=24+date P.length by unfold date;omega,Ruler.add,next]
  exact body e f

theorem Lane.after (h : Lane x j P i 0 n b u) :
    Loaded (frame x (advance n (P.length+1))) (start j n (P.length+1)) (select i n b) u := by
  rw [advance,Ruler.add]
  exact high h.header.1 h.header.2

end Rule30.TrackSpool.Spindle.Reel

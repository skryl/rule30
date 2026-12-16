import Rule30.CopperGuardBatchSwitch

/-!
Every true command head on the preserved rays supplies a common
physical trace with polarity given by its bit, at every ordinary
tick after launch. In particular the shared date sees the real K
bit on each delayed positive. A launch-cell flip complements that
tap at contact even on the longest lag.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

def ray (s n i : Nat) := (clock s n).tap (i+1)
def emitter (s n i t : Nat) := ray s n i-(socket s n).station+↑t
def voltage (s n j : Nat) (b : Bool) (i t : Nat) :=
  run (initialRow s n j b) t (emitter s n i t)
def reference (s n i d : Nat) :=
  frame ((clock s n).row (bias (clock s n) (rank s n)+2^i)) d (ray s n i)
def gauge (s n j : Nat) (b : Bool) (i d : Nat) :=
  voltage s n j b i (tick s n j b i+d) == reference s n i d

variable (s n : Nat)

theorem carried (i u d : Nat) :
    let c := clock s n
    let a := bias c (rank s n)+2^i
    frame (c.row (a+2^(i+1)*u)) d (ray s n i)=
      (reference s n i d ^^ decide (u%2=1)) := by
  let c := clock s n
  let a := bias c (rank s n)+2^i
  let r := ray s n i
  have e := c.periodic a (i+1) u
  have g := c.stride a (i+1) u
  dsimp only
  cases z : decide (u%2=1) with
  | false =>
    rw [z,Bool.xor_false] at g
    rw [Bool.xor_false]
    apply Ruler.same (a:=r) _ _ _ (Int.le_refl _)
    intro k l
    by_cases p : k=r
    · rw [p];exact g
    exact e _ (show r<k by omega)
  | true =>
    rw [z,Bool.xor_true] at g
    have f : Rightmost (c.row (a+2^(i+1)*u)) (c.row a) (c.tap (i+1)) := by
      refine ⟨?_,e⟩
      rw [g];simp
    rw [Bool.xor_true]
    exact Bool.eq_not_of_ne (Ruler.front f d).1

variable (j : Nat) (h : j≤s)
include h

theorem suffix (b : Bool) (i : Nat) (a : i≤rank s n) (x : Int) (l : ray s n i≤x) :
    frame (seed s n (input s n j b)) (tick s n j b i) x=
      (clock s n).row (bias (clock s n) (rank s n)+
        mult s n*age i (current s n j b i).tape) x := by
  have r : (socket s n).ray≤x := by
    rcases Nat.eq_or_lt_of_le a with rfl|v
    · exact l
    exact Int.le_trans (Int.le_of_lt ((clock s n).decreasing (Nat.succ_lt_succ v))) l
  rw [Ruler.same (above s n (input s n j b)) _ _ r,tick,stride,Nat.mul_assoc]
  change frame ((clock s n).row (entry s n (input s n j b)))
    ((clock s n).P*(mult s n*stamp s n j b i)) x=_
  rw [←(clock s n).add,entry,Nat.add_assoc,←Nat.mul_add,absolute _ _ _ h]

theorem movie (b : Bool) (i : Nat) (a : i≤rank s n) (r : Bool) (w : Word)
    (e : (current s n j b i).tape=r::w) (d : Nat) :
    voltage s n j b i (tick s n j b i+d)=(reference s n i d ^^ (!r)) := by
  change frame (initialRow s n j b) _ (ray s n i-(socket s n).station)=_
  rw [physical,Ruler.add,Ruler.same (suffix s n j h b i a) _ _ (Int.le_refl _),e]
  obtain ⟨u,g,t⟩ := factor i (mult s n) (residue s n) r w
  rw [g,←Nat.add_assoc,carried,t]
  cases r <;> rfl

theorem raw (b : Bool) (i : Nat) (a : i≤rank s n) (r : Bool) (w : Word)
    (e : (current s n j b i).tape=r::w) (d : Nat) : gauge s n j b i d=r := by
  rw [gauge,movie _ _ _ h _ _ a _ _ e]
  cases r <;> cases reference s n i d <;> decide

theorem fromHead (b : Bool) (d : Nat) :
    voltage s n j b (rank s n) (tick s n j b (rank s n)+d)=
      (reference s n (rank s n) d ^^ (!b)) := by
  have e := onTime s n j h b
  cases a : (current s n j b (rank s n)).tape with
  | nil => rw [a] at e;contradiction
  | cons u w =>
    rw [a,List.head?_cons] at e
    rw [Option.some.inj e] at a
    exact movie _ _ _ h _ _ (Nat.le_refl _) _ _ a d

theorem aligned :
    reference s n (rank s n) (stride s n*gap s n j)=true := by
  have f := fromHead s n j h false (stride s n*gap s n j)
  rw [offset _ _ _ h,voltage,emitter,show ray s n (rank s n)=(clock s n).tap
    (rank s n+1) from rfl,rayOrigin,capture _ _ _ _ h] at f
  cases a : reference s n (rank s n) (stride s n*gap s n j) <;> rw [a] at f <;> first | rfl | contradiction

theorem retention :
    let t := tick s n j false (rank s n)
    let u := emitter s n (rank s n) t
    let x := run (initialRow s n j false) t
    Rightmost (run (Copper.flip x u) (stride s n*gap s n j))
      (scene s n j false) (socket s n).origin := by
  dsimp only
  let t := tick s n j false (rank s n)
  let u := emitter s n (rank s n) t
  let x := run (initialRow s n j false) t
  have g : Rightmost (Copper.flip x u) x u := by
    refine ⟨by simp [Copper.flip],?_⟩
    intro i l
    rw [Copper.flip,if_neg (by omega)]
  have a := g.after (stride s n*gap s n j)
  have e : t+stride s n*gap s n j=(socket s n).tick := offset _ _ _ h
  have p : u+↑(stride s n*gap s n j)=(socket s n).origin := by
    rw [←rayOrigin,←e]
    unfold u emitter ray;omega
  rw [p,show run x (stride s n*gap s n j)=scene s n j false by
    rw [show x=run (initialRow s n j false) t from rfl,←run_add,e];rfl] at a
  exact a

end Rule30.Copper.GuardBatch

import Rule30.ClockRecurrenceRun
import Rule30.PacketSpatial

/-!
An eventually repeating program has a common eventually periodic
western exterior for both inputs. Returning to the same cold row
determines each next western bit from a bounded eastern window.
-/
namespace Rule30.ClockRecurrence
open Ruler (frame)
open Diagonal.Packets

def Repeat (p : Stream) (k m : Nat) := ∀ i≥k, p (i+m)=p i

variable {p : Stream} {k m : Nat}

theorem Repeat.stock (h : Repeat p k m) :
    stock p (k+m) = stock p k := by
  have f (n i : Nat) (l : k≤i) : approx p (i+m) n=approx p i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [approx,approx,h i l,show i+m+1=i+1+m by omega,ih (i+1) (by omega)]
  funext i
  exact congrFun (f (-i).toNat k (Nat.le_refl _)) i

theorem distance_add (p : Stream) (i k m : Nat) :
    distance p i (k+m) = distance p i k + distance p (i+k) m := by
  induction k generalizing i with
  | zero => simp [distance]
  | succ k ih =>
    rw [show k+1+m=k+m+1 by omega,distance,distance,ih,
      show i+1+k=i+(k+1) by omega,Nat.add_assoc]

theorem below (a : Total p) (b : Bool) (n : Nat) (i : Int)
    (hi : i < -(distance p 0 n:Int)) :
    frame (seed p 0 b) (time p 0 n) i=stock p n (i+distance p 0 n) := by
  have h := ((init p 0 b).run a n).1
  rw [Nat.zero_add] at h
  have e := h (i+distance p 0 n) (by omega)
  rwa [move,turn,ClockAlarm.shift,show i+distance p 0 n+ -(distance p 0 n:Int)=i by omega] at e

theorem Repeat.returned (h : Repeat p k m) (a : Total p) (b : Bool) (i : Int)
    (hi : i < -(distance p 0 (k+m):Int)) :
    frame (seed p 0 b) (time p 0 (k+m)) i=
      frame (seed p 0 b) (time p 0 k) (i+distance p k m) := by
  have d := distance_add p 0 k m
  rw [Nat.zero_add] at d
  rw [below a _ _ _ hi,below a _ _ _ (by omega),h.stock]
  congr 1
  omega

theorem window {x : Row} {s t d : Nat} {j : Int} (pos : 0<d)
    (h : ∀ i≤j, frame x t i=frame x s (i+d)) :
    Spatial.Determined x j (max (2*t) (d+2*s)) := by
  intro i hi l hl e
  apply Spatial.cancel (t:=t) (fun n hn le => e n hn (by omega))
  change frame x t i=frame x t l
  rw [h _ hi,h _ hl]
  apply Spatial.cone
  intro n hn
  have w := e (d+n) (by omega) (by omega)
  rwa [Int.natCast_add,←Int.add_assoc,←Int.add_assoc] at w

def bound (p : Stream) (k m : Nat) :=
  2^max (2*time p 0 (k+m)) (distance p k m+2*time p 0 k)

theorem Repeat.west (h : Repeat p k m) (a : Total p) (u : 0<m) (b : Bool) :
    Spatial.Repeats (seed p 0 b) (-(distance p 0 (k+m):Int)-1) (bound p k m) :=
  (window (j:=-(distance p 0 (k+m):Int)-1) (d:=distance p k m) (s:=time p 0 k) (t:=time p 0 (k+m))
    (Nat.lt_of_lt_of_le u (length_le ..)) (fun i hi => h.returned a b i (by omega))).repeats

theorem east (p : Stream) (b : Bool) (i : Int) (h : 0<i) :
    seed p 0 b i=false := by rw [seed,if_neg (by omega),cold _ _ _ (by omega)]

end Rule30.ClockRecurrence

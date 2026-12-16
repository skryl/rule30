import Rule30.ForwardLoomCycleLiveSync

/-! All ordinary frames are unchanged. At the sentinel the
last 36 ticks have a common template, aligning the live tail. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam
open Watched.Control (Rail build)

def sentinel (o : Bool) := returnPath o++Cycle.tail false true
def raw : Bool → Word → Word
  | o,[] => sentinel o
  | o,c::w => Cycle.frame o c++Live.raw (!o) w

def rail (o : Bool) (w : Word) := Recall.pre (Live.raw o w) supply
def scan (o : Bool) (w : Word) (x : Nat) := build (Live.rail o w) x
def input (w : Word) := Live.scan false w Cycle.initial
def size (n : Nat) := 20+8370*n
def Fixed (u : Rail) (n : Nat) := ∀i≥Live.size n,u i=supply i

theorem lengthSentinel (o : Bool) : (sentinel o).length=54 := rfl

theorem length (o : Bool) (w : Word) : (Live.raw o w).length=54*(w.length+1) := by
  induction w generalizing o with
  | nil => exact lengthSentinel _
  | cons c w ih =>
    rw [Live.raw,List.length_append,Cycle.size,ih,List.length_cons,Nat.mul_succ _ (w.length+1)]
    omega

theorem Fixed.next {u : Rail} {s : Nat} (g : Fixed u s) (w : Word) (e : w.length=54) :
    Fixed (Recall.pre w u) (s+1) := by
  have r : ∀v : Word,v.length≤54 → Tail s v.length (Recall.pre v u) := by
    intro v l
    induction v with
    | nil =>
      have h : ground (54-0)=supply := by
        rw [show 54-0=0+18+18+18 from rfl,period,period,period]
        rfl
      change Tail s 0 u
      unfold Tail
      rw [h]
      exact g
    | cons c v ih =>
      rw [List.length_cons] at l ⊢
      exact (ih (by omega)).more (by omega) c
  have v := r w (by omega)
  rw [e] at v
  intro i l
  apply v
  rw [show offset 54=655 by decide +kernel]
  unfold Live.size at l
  omega

theorem fixed (o : Bool) (w : Word) : Fixed (Live.rail o w) (w.length+1) := by
  have r : Fixed supply 0 := fun _ _ => rfl
  induction w generalizing o with
  | nil => exact r.next _ (lengthSentinel o)
  | cons c w ih =>
    rw [Live.rail,Live.raw,Recall.append,List.length_cons]
    exact (ih (!o)).next _ (Cycle.size o c)

end Rule30.ForwardLoom.Cycle.Live

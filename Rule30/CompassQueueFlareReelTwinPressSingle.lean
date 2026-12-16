import Rule30.CompassQueueFlareReelTwinPressRead

/-! At any one-pair contact the same write consumes the high, produces the empty decoded tape, and breaks the clock at the next low strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def One (f : Nat → Row) (s : Nat) :=
  Quiet (Latch.beat f) ∧ s%11=6 ∧ Stable f s ∧
  trio (f (s-1))=0 ∧ read f s=low [false,true]

/-- An unmodified generated high is consumed and reappended. A controlled high
is read as zero, so the next state lacks precisely its 01 replacement. -/
def Switch (f : Nat → Row) (s n : Nat) :=
  read f s=low (live (n+1)) ∧ read f (s+1)=high (true::live n) ∧ f (s+1) 9=true ∧
  read (cut f s) s=read f s ∧
  read (cut f s) (s+1)=high (false::live n) ∧ cut f s (s+1) 9=false ∧
  read (cut f s) (s+22)=low (live n)

variable {n : Nat}

theorem Switch.steps (h : Switch f s n) :
    Spool.Next (read f s) (read f (s+1)) ∧
    Spool.Next (read f (s+1)) (low (live (n+1))) ∧
    Spool.Next (read (cut f s) (s+1)) (read (cut f s) (s+22)) := by
  rw [h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2]
  refine ⟨first_zero _,?_,second_zero _⟩
  rw [←end_pair]
  exact second_step _

theorem One.repeat (h : One f s) (k : Nat) : One f (s+22*k) := by
  by_cases e : k=0
  · subst k;exact h
  have u := h.2.2.1
  have p : Latch.Guard (f (s+22*k-2)) 9 := by
    rw [show s+22*k-2=s+(22*k-2) by omega,←show (22*k-2)%11=9 by omega];exact u _
  have q : Latch.Guard (f (s+22*k-1)) 10 := by
    rw [show s+22*k-1=s+(22*k-1) by omega,←show (22*k-1)%11=10 by omega];exact u _
  have r : Latch.Guard (f (s+22*k)) 0 := by
    rw [←show (22*k)%11=0 by omega];exact u _
  have z : f (s+22*k) 2=true := r.1 2 (by decide)
  refine ⟨h.1,by have := h.2.1;omega,u.repeat k,pattern q (by decide),?_⟩
  rw [read,decode,z,Bool.not_true,Bool.and_false,tag,pattern r (by decide),
    pattern q (by decide),pattern p (by decide)]
  rfl

theorem single (e : a≠b) (k : Nat) : One (lane a b) (pairTime k) := by
  have h : One (lane a b) 17 := by
    refine ⟨Twin.single e,by decide,guard e,previous e,?_⟩
    rw [eight]
    cases a <;> cases b <;> first | rfl | contradiction
  exact h.repeat k

theorem One.hit (h : One f s) : Hit (Latch.beat (cut f s)) (s+22) := by
  have u : Latch.Guard (f (s+1)) 1 := h.2.2.1 1
  have p := h.2.1
  refine ⟨?_,?_,?_,by omega,?_⟩
  · intro t l
    by_cases a : t≤s
    · rw [Latch.beat,untouched _ a];exact h.1 t
    obtain ⟨i,rfl⟩ : ∃i : Nat,t=s+1+i := ⟨t-(s+1),by omega⟩
    rw [Latch.beat,later,live_clock u (by omega),clock,clock]
    exact same (by omega)
  · rw [Latch.beat,show s+22=s+1+21 by omega,later]
    exact (terminal u).2
  · rw [clock,same (j:=40+39*6) (by omega)];rfl
  rw [clock,same (j:=40+39*5) (by omega)];rfl

theorem One.empty (h : One f s) : read (cut f s) (s+22)=low [] := by
  have z := h.hit.first.1
  have p : cut f s (s+22-1) 2=false := z.2.1
  have q : cut f s (s+22) 2=false := z.2.2
  rw [read,decode,p,q];rfl

theorem side (h : Latch.Guard x 1) : trio (push x)=3 := by
  have u : x 7=true :=
    (word_bit _ 6 (show 1<7 by decide)).symm.trans (by rw [seven h];rfl)
  have v : x 2=true := h.1 _ (by decide)
  simp only [trio,push,Int.reduceEq,if_true,if_false,Bool.false_eq_true,u,v];rfl

theorem One.switch (h : One f s) : Switch f s 0 := by
  have u : Latch.Guard (f (s+1)) 1 := h.2.2.1 1
  have q : Latch.Guard (f s) 0 := h.2.2.1 0
  have z : f (s+1) 2=true := u.1 2 (by decide)
  have p := h.2.2.2.1
  refine ⟨h.2.2.2.2,?_,raw u,view_copy (fun i e => untouched f e),?_,?_,h.empty⟩
  · rw [read,Nat.add_sub_cancel,show s+1-2=s-1 by omega,decode,z,Bool.not_true,
      Bool.and_false,tag,pattern u (by decide),pattern q (by decide),p]
    rfl
  · have a : push (f (s+1)) 2=true := z
    rw [high_cut,show s+1-2=s-1 by omega,decode,a,Bool.not_true,Bool.and_false,tag,
      side u,pattern q (by decide),p]
    rfl
  rw [pressed];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

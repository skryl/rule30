import Rule30.CompassQueueFlareReelLatchWave

/-! The unedited two-pair branch and one-clear one-pair branch are permanently quiet. A second clear produces both Reel Full alarms on the same trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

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

theorem Pool.left (h : Pool f) (d k : Nat) : Guard (once f d (lowAt d k)) 0 := by
  rw [show lowAt d k=early d+21+22*k by unfold lowAt early;omega]
  simpa only [show 22*k%11=0 by omega] using h.kept d (22*k)

theorem Pool.right (h : Pool f) (d k : Nat) : Guard (once f d (late d k)) 3 := by
  rw [show late d k=early d+21+(22*k+3) by unfold late lowAt early;omega]
  simpa only [show (22*k+3)%11=3 by omega] using h.kept d (22*k+3)

theorem Pool.one_low (h : Pool f) (d k : Nat) :
    decode (once f d (lowAt d k))=Reel.low [false,true] ∧
    once f d (lowAt d k) 8=false := by
  have w := h.left d k
  have e : once f d (lowAt d k) 7=true :=
    (word_bit _ 6 (show 1<6 by decide)).symm.trans (by rw [w.low];rfl)
  have u : once f d (lowAt d k) 8=false :=
    (word_bit _ 6 (show 2<6 by decide)).symm.trans (by rw [w.low];rfl)
  rw [decode,w.1 _ (by decide),w.1 _ (by decide),e]
  exact ⟨rfl,u⟩

theorem Pool.one_high (h : Pool f) (d k : Nat) :
    decode (once f d (late d k))=Reel.high [true] ∧ once f d (late d k) 9=true ∧
    decode (twice f d k (late d k))=Reel.high [false] ∧ twice f d k (late d k) 9=false := by
  have w := h.right d k
  rw [twice,edit,decode,decode]
  simp only [Copy.flip,Int.reduceEq,Bool.false_eq_true,if_false,if_true]
  rw [w.1 _ (by decide),w.1 _ (by decide),w.six.2.1,w.six.2.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem next_low (d k : Nat) : lowAt d (k+1)=late d k+19 := by unfold late lowAt;omega

theorem Pool.empty (h : Pool f) (d k : Nat) :
    decode (twice f d k (lowAt d (k+1)))=Reel.low [] := by
  rw [next_low,twice,after]
  exact (h.right d k).finish.2.2

theorem Pool.hit (h : Pool f) (d k : Nat) : Hit (beat (twice f d k)) (lowAt d (k+1)) := by
  rw [next_low]
  have z := h.right d k
  refine ⟨?_,?_,?_,by omega,?_⟩
  · intro t l
    by_cases a : t<late d k
    · rw [beat,twice,before _ a];exact h.one_quiet d t
    obtain ⟨i,rfl⟩ : ∃i : Nat,t=late d k+i := ⟨t-late d k,by omega⟩
    rw [beat,twice,after,z.early_clock (by omega),clock,clock]
    exact same (by unfold late lowAt start;omega)
  · rw [beat,twice,after];exact z.finish.2.1
  · rw [clock,same (j:=40+39*6) (by unfold late lowAt start;omega)];rfl
  rw [clock,same (j:=40+39*5) (by unfold late lowAt start;omega)];rfl

def localStep (f : Nat → Row) := ∀ t : Nat,f (t+1) 2=Rule30.step (f t) 2

theorem Pool.localStep (h : Pool f) : Latch.localStep f := by
  intro t
  rw [Rule30.step,h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),
    show (38+(2-1)+39*↑t:Int)=38+2+39*↑t-1 by omega,
    show (38+(2+1)+39*↑t:Int)=38+2+39*↑t+1 by omega,Flare.tick]
  exact same (by omega)

theorem localStep.edit (h : localStep f) (s : Nat) : localStep (change f s) := by
  intro t
  by_cases a : s≤t
  · rw [onward f a]
  rw [before f (by omega : t<s),←h]
  by_cases b : t+1=s
  · rw [b,Latch.edit,Copy.flip,if_neg (by decide)]
  rw [before f (by omega)]

theorem localStep.observed (h : localStep f) (y : Full.detector.fires (f t)) :
    double (beat f) (t+1) := by
  obtain ⟨a,b,c⟩ := (Full.panel _).mp y
  refine ⟨by omega,?_,?_⟩
  · rw [beat,Nat.add_sub_cancel,b]
  rw [beat,h,Rule30.step,show (2:Int)-1=1 by decide,show (2:Int)+1=3 by decide,a,b,c]
  rfl

theorem Pool.spatial (h : Pool f) (d k : Nat) :
    First (fun t => Full.detector.fires (twice f d k t)) (lowAt d (k+1)-1) := by
  constructor
  · dsimp only
    rw [next_low,show late d k+19-1=late d k+18 by omega,twice,after]
    exact (h.right d k).finish.1
  intro t a y
  exact (h.hit d k).first.2 (t+1) (by omega)
    (((h.localStep.edit (early d)).edit (late d k)).observed y)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

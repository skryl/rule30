import Rule30.CopperLoopPick

/-! The two preparations share the same launch point, polarity,
stationary receiver and packet time. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

def word (k : Nat) (b : Bool) :=
  if direct k then Coupler.key b else if b then 0x78e86cc7 else 0x08e86cc7

def plate (k : Nat) (b : Bool) : Row := fun i =>
  if i≤31 then lay 0 4 (word k b) i else step (tail k) i

def edited (x : Row) : Row := fun j => if j=31 then true else x j

variable (k : Nat) (b : Bool)

theorem floor : Lower (plate k b) 0 4 := by
  intro i
  rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.lower]

theorem polarity : plate k b 31=b := by
  rw [plate,if_pos (by decide),word]
  split <;> cases b <;> decide +kernel

theorem upperPart (i : Int) (h : 31<i) :
    plate k b i=run anchor (delay k+shift k) (i+↑(shift k)) := by
  rw [plate,if_neg (by omega),show delay k+shift k=delay k-1+shift k+1 by unfold delay;omega,
    run,step,step]
  unfold tail
  rw [show i-1+↑(shift k)=i+↑(shift k)-1 by omega,
    show i+1+↑(shift k)=i+↑(shift k)+1 by omega]

theorem zeroTail (a : direct k=false) (i : Int) (h : 31<i) (l : i≤108) :
    plate k b i=false := by
  rw [plate,if_neg (by omega),step,stripped k a _ (by omega) (by omega),
    stripped k a _ (by omega) (by omega),stripped k a _ (by omega) (by omega)]
  rfl

theorem anchored (a : direct k=true) : Coupler.Panel (plate k b) 0 := by
  apply (Coupler.panel 0 b).free
  intro i l
  rw [plate,if_pos (by omega),word,if_pos a];rfl

theorem other (a : direct k=false) :
    fits (plate k b) (if b then 0x78e86cc7 else 0x08e86cc7) := by
  intro i l
  by_cases e : i≤31
  · rw [plate,if_pos e,word,if_neg (by simp [a])]
  rw [zeroTail k b a _ (by omega) l,lay,if_neg (by omega)]
  symm
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show (if b then 0x78e86cc7 else 0x08e86cc7)<2^31 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem send :
    trace (plate k false) 0 4 72 ∧
    Queue.Tower.Sentry.Canal.Pulse (run (plate k false) 72) 0 := by
  cases e : direct k
  · exact fire (other k false e)
  exact (anchored k false e).fire (polarity k false)

theorem quiet : Off (plate k true) 0 := by
  cases e : direct k
  · exact block (other k true e) (.inl rfl)
  exact ((anchored k true e).block (polarity k true)).1

theorem suppress : Off (edited (plate k false)) 0 := by
  cases e : direct k
  · apply block (z:=0x48e86cc7) _ (.inr rfl)
    intro i l
    rw [edited]
    split
    · subst i;decide +kernel
    rw [other k false e _ l]
    by_cases v : i≤0
    · rw [lay,lay,if_pos v,if_pos v]
    rw [lay,lay,if_neg v,if_neg v]
    have z : (0x48e86cc7:Nat)=0x08e86cc7 ^^^ 2^30 := by decide +kernel
    rw [z,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
    rfl
  exact ((show Coupler.Panel (edited (plate k false)) 0 from
    (anchored k false e).free (fun j u => by rw [edited,if_neg (by omega)])).block
    (by rw [edited,if_pos (by decide)])).1

end Rule30.Copper.Loop

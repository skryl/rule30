import Rule30.CouplerCompactReplay

/-! A finite certificate. Each row records n internal sites and
one external bit. The west side has no free parameters. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

def read (a : Int) (w : Nat → Nat) (t : Nat) : Row := fun i =>
  if i<a then bit (2+(i-a)+39*↑t) else (w t).testBit (i-a).toNat

structure Chart (a : Int) (n m : Nat) (w : Nat → Nat) : Prop where
  positive : 0<m
  bounded : ∀t≤11*m,w t<2^(n+1)
  start : Ready (read a w 0) a
  high : ∀j<m,read a w (11*j) (a+3)=true
  edge : ∀t<11*m,∀j≤n,
    step (read a w t) (a-1+↑j)=read a w (t+1) (a-1+↑j)
  returns : ∀j<n,read a w (11*m) (a+↑j)=read a w 0 (a+↑j)

def Finite (a : Int) (n : Nat) := ∃m,m≤2^n ∧ ∃w,Chart a n m w

variable {w : Nat → Nat}

theorem fromChart (h : Chart a n m w) : Loop (read a w) a n m := by
  refine ⟨h.positive,h.start,h.high,?_,?_⟩
  · intro t b i l
    by_cases g : i<a-1
    · rw [step,read,read,read,read,if_pos (by omega),if_pos (by omega),
        if_pos (by omega),if_pos (by omega),
        show 2+(i-1-a)+39*↑t=2+(i-a)+39*↑t-1 by omega,
        show 2+(i+1-a)+39*↑t=2+(i-a)+39*↑t+1 by omega,tick]
      congr 1;omega
    rw [show i=a-1+↑(i-(a-1)).toNat by omega]
    exact h.edge t b _ (by omega)
  intro i l
  by_cases y : i<a
  · rw [read,read,if_pos y,if_pos y];apply same;omega
  rw [show i=a+↑(i-a).toNat by omega]
  exact h.returns _ (by omega)

theorem shaped (h : Survives x a k) (t : Nat) (b : t≤11*k) :
    Base (run x t) a (2+39*↑t) := by
  have v := before h.1 (k:=t/11) (fun i e => h.2 i (by omega))
  by_cases z : t=11*k
  · rw [show t/11=k by omega] at v
    rw [z]
    exact v.1.1.phase (by omega)
  have g := hold v.1 (fun p => h.2 _ (by omega) (v.2.1.mp p)) (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at g
  exact g.1.phase (by omega)

def save (x : Row) (a : Int) (n u t : Nat) := word (run x (11*u+t)) a (n+1)

theorem saved (h : Survives x a k) (n u t : Nat) (b : 11*u+t≤11*k) :
    Same a (n+1) (read a (save x a n u) t) (run x (11*u+t)) := by
  intro i l
  by_cases g : i<a
  · rw [read,if_pos g,shaped h _ b i g];apply same;omega
  rw [read,if_neg g,save,word_bit _ _ (by omega)]
  congr 1;omega

end Rule30.Coupler.Wicket.Compact

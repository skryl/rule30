import Rule30.TrackFrontRestartTree

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

open Decision (code)

def key (x : Row) (a : Int) (j : Nat) := code x a (6+j)
def score (x : Row) (a : Int) := readRank 32 0 (key x a)

variable {x : Row} {a : Int} {m n z t : Nat}

theorem alternatives (x : Row) (a : Int) (n : Nat) :
    word x a (n+1)=word x a n ∨ word x a (n+1)=word x a n+2^n := by
  have h := short x a (n+1)
  rw [Nat.pow_succ] at h
  have c := Center.Reverse.crop x a n
  by_cases l : word x a (n+1)<2^n
  · left
    rwa [Nat.mod_eq_of_lt l] at c
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at c
  omega

theorem cycleCheck (g : Gate x a) (f : ¬fire x a)
    (l : m+t=11) (r : transit n z m (word (run x t) a n)=true) :
    transit n z 0 (word (run x 11) a n)=true := by
  induction m generalizing t with
  | zero =>
    rwa [show t=11 by omega] at r
  | succ m ih =>
    rw [transit] at r
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at r
    apply ih (t:=t+1) (by omega)
    have y := Center.Masks.word_next (run x t) (a-1) n
    have e := Coupler.Wicket.hold g f (t:=t) (by omega)
    rw [Int.sub_add_cancel,e.1 _ (by omega),
      show 2+39*↑t+(a-1-a)=1+39*↑(10-m:Nat) by omega] at y
    rw [run,y]
    rcases alternatives (run x t) a n with j|j
    · rw [j];exact r.1
    rw [j]
    rcases r.2 with k|k
    · rw [←k];exact r.1
    exact k

theorem start (good : check 32 6 62 0=true) (x : Row) (a : Int) (h : word x a 6=62) :
    ∃n,6≤n ∧ n≤38 ∧ 0<score x a ∧
      transit n (score x a) 11 (word x a n)=true := by
  have s : Prefix (code x a) 6 62 := by
    intro j l
    rw [←h,Center.word_bit _ _ l]
    rfl
  obtain ⟨n,w,l,u,c,d,v⟩ := visit good s (by decide)
  rw [leaf,Bool.and_eq_true,decide_eq_true_eq] at v
  refine ⟨n,l,u,v.1,?_⟩
  rw [Decision.crop c (Nat.le_refl _)]
  rw [d]
  exact v.2

theorem drops (good : check 32 6 62 0=true) (g : Gate x a) (f : ¬fire x a)
    (h : word x a 6=62) (e : word (run x 11) a 6=62) :
    score (run x 11) a < score x a := by
  obtain ⟨n,l,u,_,v⟩ := start good x a h
  have t := cycleCheck g f (m:=11) (t:=0) (by decide) v
  rw [transit,decide_eq_true_eq] at t
  have k : word (run x 11) a n%64=62 :=
    (Port.shrink _ _ _ _ l).trans e
  refine Nat.lt_of_le_of_lt (refineRank good (by omega : n-6≤32) ?_) (t k)
  intro j r
  rw [Center.word_bit _ _ (by omega),key,Decision.code]

end Rule30.TrackFront.Restart

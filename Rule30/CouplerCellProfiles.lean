import Rule30.CouplerCellDrive

/-! The 22 vertical samples on the input column fit a language of
fifty words after just one low. The second varying column is retained
during this check. -/
namespace Rule30.Coupler.Wicket.Cell.Drive
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

abbrev Node := Nat × Bool × Bool

def push (w t : Nat) (b : Bool) := if b then w ||| 2^t else w

def trace (x : Row) (a : Int) : Nat → Nat
  | 0 => 0
  | t+1 => push (trace x a t) t (run x t (a+10))

def profile (x : Row) (a : Int) := trace x a 22

theorem digit {j : Nat} (l : j<t) :
    (trace x a t).testBit j=run x j (a+10) := by
  have g (s : Nat) : ∀n,s≤n → (trace x a s).testBit n=false := by
    induction s with
    | zero => simp [trace]
    | succ s ih =>
      intro n e
      rw [trace,push]
      split
      · rw [Nat.testBit_or,ih n (by omega),Nat.testBit_two_pow,decide_eq_false (by omega)]
        rfl
      exact ih _ (by omega)
  induction t with
  | zero => omega
  | succ t ih =>
    rw [trace,push]
    by_cases e : j=t
    · subst j
      cases z : run x t (a+10) <;> simp [g t t (by omega),Nat.testBit_or,Nat.testBit_two_pow]
    split
    · rw [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.or_false]
      exact ih (by omega)
    exact ih (by omega)

def moves (t : Nat) (p : Node) : List Node :=
  if localRule (west t) (east t) p.2.1=east (t+1) then
    [false,true].map (fun z => (push p.1 t p.2.1,localRule (east t) p.2.1 p.2.2,
      localRule p.2.1 p.2.2 z))
  else []

def states : Nat → List Node
  | 0 => [(0,false,false),(0,false,true)]
  | t+1 => ((states t).flatMap (moves t)).eraseDups

private theorem keep (w : Node) (s v : List Node) (h : w∈s ∨ w∈v) :
    w∈List.eraseDups.loop s v := by
  induction s generalizing v with
  | nil => simpa [List.eraseDups.loop] using h
  | cons x s ih =>
    rw [List.eraseDups.loop]
    rw [List.mem_cons] at h
    split
    · rename_i m
      apply ih
      rcases h with (rfl|g)|g
      · exact .inr (List.mem_of_elem_eq_true m)
      · exact .inl g
      exact .inr g
    apply ih
    rcases h with (rfl|g)|g
    · exact .inr List.mem_cons_self
    · exact .inl g
    exact .inr (List.mem_cons_of_mem _ g)

theorem progress (h : Loaded x a) (z : x (a+10)=false) (l : t≤22) :
    (trace x a t,run x t (a+10),run x t (a+11)) ∈ states t := by
  have d (j : Nat) (e : j≤22) := pair h (k:=1)
    (fun i b => by rw [show i=0 by omega,Nat.mul_zero,run,z]) (t:=j) e
  induction t with
  | zero => cases p : x (a+11) <;> simp [trace,run,z,states,p]
  | succ t ih =>
    rw [states]
    apply keep _ _ [] (.inl _)
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    have r := (d (t+1) l).2
    have v := d t (by omega)
    rw [run,step,show a+9-1=a+8 by omega,show a+9+1=a+10 by omega,v.1,v.2] at r
    rw [moves,if_pos r,List.mem_map]
    refine ⟨run x t (a+12),by simp,?_⟩
    dsimp only
    rw [trace,run,step,step,show a+10-1=a+9 by omega,show a+11-1=a+10 by omega,
      show a+10+1=a+11 by omega,show a+11+1=a+12 by omega,v.2]

def coarse := [0x17000,0x97000,0x147000,0x157000,0x297000].flatMap (fun p =>
    [0,4,10,20,42,84,170,340,682,1364].map (p+·))

set_option maxHeartbeats 8000000 in
theorem screen : ∀p∈states 22,p.1∈coarse := by decide +kernel

theorem coarseProfile (h : Loaded x a) (z : x (a+10)=false) : profile x a∈coarse :=
  screen _ (progress h z (by decide : 22≤22))

end Rule30.Coupler.Wicket.Cell.Drive

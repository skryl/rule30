import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteDecisionHead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same receiver works for every table. Its decision appears
on the contact and is read back as the next ordinary marker.
-/

namespace Field.Write.Decision
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}

variable {a : Key} {v : Shape} {f : Table}

theorem dispatch (hn : 2≤n) (h : Running x n i c) (p : drop x n=load f s) :
    let y := steps x 16
    Future y (n+14) (rest (encode f).1 (shape c (i==0))) ∧
    Window y (n+14) 17 (Resolve.present (f (classify (2*i+c.toNat)))).testBit ∧
    drop y (n+31)=Resolve.receiver s := by
  obtain ⟨u,w,t⟩ := before (a:=(encode f).1) (pol:=(encode f).2) hn (headTrace h) p
  have r := inlet hn u w t
  rw [encoded,classified] at r
  rw [classified]
  exact r

theorem pin (hn : 2≤n) (h : Running x n i c) (p : drop x n=load f s) :
    steps x 16 (n+14)=f (classify (2*i+c.toNat)) := by
  have g := (dispatch hn h p).2.1 0 (by decide)
  rw [Nat.add_zero] at g
  rw [g]
  cases f (classify (2*i+c.toNat)) <;> rfl

theorem receive (hn : 2≤n) (h : Future x (n+14) (rest a v))
    (w : Window x (n+14) 17 (Resolve.present b).testBit)
    (p : drop x (n+31)=Resolve.receiver s) :
    Running (steps x 86) (n+149) 0 b ∧ drop (steps x 86) (n+149)=s := by
  have l : 4≤(rest a v).length := by cases a <;> cases v <;> decide
  have q := emitted a v b
  rw [past_irrelevant l _ _ _ (trace x (n+14) 4)] at q
  have g := examine_ok (l:=15) (by omega) w rfl h q
  rw [Nat.add_assoc] at g
  obtain ⟨u,t⟩ := Live.split g
  have k : trace (steps x 2) (n+31) 2=Resolve.next := u
  have y : drop (steps x 2) (n+31)=prefixTape Resolve.finish (reserve 7 s) := by
    rw [Repeat.before,k,p,Resolve.receiver,Repeat.packed]
  obtain ⟨v,r⟩ := packet (Resolve.follow b) (by omega) ⟨t⟩ y
  have e : drop (steps x 2) (n+149)=reserve 7 s := Field.endStock y
  have j : trace (steps (steps x 2) 84) (n+149) 84=stack 7 := v
  rw [show 86=2+84 by decide,steps_add]
  exact ⟨⟨rfl,r⟩,by rw [Repeat.before,j,e,reserve,Repeat.packed]⟩

theorem branch (hn : 2≤n) (h : Running x n i c) (p : drop x n=load f s) :
    Running (steps x 102) (n+149) 0 (f (classify (2*i+c.toNat))) ∧
    drop (steps x 102) (n+149)=s := by
  obtain ⟨u,w,t⟩ := dispatch hn h p
  rw [show 102=16+86 by decide,steps_add]
  exact receive hn u w t

def assign (x : Tape) (n : Nat) (b : Bool) :=
  RingScan.replace (steps x 16) (n+14) b

theorem trial (hn : 2≤n) (h : Running x n i c) (p : drop x n=load f s) (b : Bool) :
    let y := steps (assign x n b) 86
    Running y (n+149) 0 b ∧ drop y (n+149)=s := by
  obtain ⟨u,w,t⟩ := dispatch hn h p
  have g : ∀r<n+14,steps x 16 r=assign x n b r :=
    fun _ e => (if_neg (Nat.ne_of_lt e)).symm
  have l := Race.Guard.agree (by omega) u g
  refine receive hn l ?_ ?_
  · intro j e
    simp only [assign,RingScan.replace,show (n+14+j=n+14)=(j=0) by simp,w j e]
    exact Resolve.setup _ _ ⟨j,e⟩
  rw [←t]
  funext j
  rw [drop,drop]
  exact if_neg (by omega : n+31+j≠n+14)

end Field.Write.Decision

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

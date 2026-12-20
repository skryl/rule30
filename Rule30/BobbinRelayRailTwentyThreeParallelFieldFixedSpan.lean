import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The input supply can be entirely arbitrary. A long enough pulse
run still puts the finite command and the first three output bits
back at their starting values. This rules out a count-preserving
zero-to-carry operation, including commands that deliberately change
the incoming raw stock every twelve ticks.
-/

namespace Field.Machine.Fixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s t : Tape} {n i j a b d w : Nat} {c u v : Bool} {f : Nat → Registers}

def Restores (s : Tape) (w j : Nat) := ∀r<w+3,fillTrace (stack j) s r=s r

structure Link (x : Tape) (n j : Nat) (t : Tape) (p q : Registers) : Prop where
  first : Running x n p.pulses p.data
  second : Running (steps x (12*j)) n q.pulses q.data
  front : Same (drop x n) t
  back : Same (drop (steps x (12*j)) n) t

theorem retime (h : Port s t d w c f) (a : Restores s w j) (i : Nat) :
    ∃x n,2≤n ∧ Link x n j t (f (i+j)) (f i) := by
  obtain ⟨y,e⟩ := launch (i+j) c s
  obtain ⟨u,b⟩ := h (by omega) y e
  conv at y => arg 3; rw [Nat.add_comm i j]
  have l := y.pulses.split.1
  have k : ∀r<w+3, drop (steps (load (i+j) c s) (12*j)) (16+56*(i+j)) r=s r := by
    intro r hr
    rw [Repeat.before,show trace _ _ _=_ from l,e]
    exact a r hr
  obtain ⟨v,g⟩ := nearby h (by omega) y.delay k
  rw [←steps_add,Nat.add_comm (12*j),steps_add] at v g
  exact ⟨_,_,by omega,u,v,b,g⟩

theorem long {r q : Registers} (hn : 2≤n) (h : Link x n j t r q) (e : j≤r.pulses) :
    r.pulses=q.pulses+j ∧ r.data=q.data := by
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le e
  have y := h.first
  rw [g] at y
  obtain ⟨l,m⟩ := unique hn y.delay h.second
  exact ⟨by omega,m⟩

theorem offset (h : Port s t d w c f) (a : Restores s w j)
    (e : j≤(f (i+j)).pulses) :
    (f (i+j)).pulses=(f i).pulses+j ∧ (f (i+j)).data=(f i).data := by
  obtain ⟨x,n,hn,u⟩ := retime h a i
  exact long hn u e

theorem everyStock (h : Port s t d w c f) (i : Nat)
    (e : 2^(w+3)≤(f (i+2^(w+3))).pulses) :
    (f (i+2^(w+3))).pulses=(f i).pulses+2^(w+3) ∧
    (f (i+2^(w+3))).data=(f i).data := offset h (restores _ _) e

theorem noZero (e : ∀i,i≤(f i).pulses)
    (z : ∀k,0<k → (f 0).data≠(f k).data) : ¬Port s t d w c f := by
  intro h
  have g := everyStock h 0 (by rw [Nat.zero_add];apply e)
  rw [Nat.zero_add] at g
  exact z _ (Nat.pow_pos (by decide)) g.2.symm

theorem boundary {r q : Registers} (h : Link x n j t r q) (a : Stable t) :
    r.pulses+1≠j := by
  intro e
  subst j
  have m := h.first
  have l : Same (drop (steps x (12*r.pulses)) n) t := by
    intro u hu
    rw [Repeat.before,show trace _ _ _=_ from m.pulses]
    exact (fillLocalMany h.front _ u hu).trans (congrFun (cycle a _) u)
  have v := h.second
  have b := h.back
  rw [Nat.mul_succ,steps_add] at v b
  exact (altered m.mark v l) b

theorem noSaturating (a : Stable t) (e : ∀i,(f (i+1)).pulses=i) :
    ¬Port s t d w c f := by
  intro h
  obtain ⟨x,n,_,u⟩ := retime h (restores (w+3) s) 0
  apply boundary u a
  rw [Nat.zero_add]
  have k := Nat.pow_pos (n:=w+3) (by decide : 0<2)
  obtain ⟨m,v⟩ := Nat.exists_eq_add_of_le (show 1≤2^(w+3) by omega)
  rw [v,Nat.add_comm 1 m,e]

end Field.Machine.Fixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

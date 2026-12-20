import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGateBranch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The low data pin becomes the marker detector on the very
same ray. At +17 the carry can already be sampled if a marker
has arrived. At +20 the release flag is high exactly then.
Otherwise +20 is +8 of the next visit, low again.
-/

namespace Field.Write.Gate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d z : Bool}

def three (c z : Bool) := ((rest c z).take 3).reverse

theorem release (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) :
    steps x 20 (n+17)=(i==0) := by
  obtain ⟨v,w,_⟩ := arrive (s:=prefixTape suffix s) hn (headTrace h) p
  let r := rest c (i==0)
  have f := Live.split (x:=steps x 17) (n:=n+17) (u:=three c (i==0)) (a:=r.drop 3)
    (by unfold three r;rw [List.reverse_reverse,List.take_append_drop];exact v)
  have l : (three c (i==0)).length=3 := by cases c <;> cases (i==0) <;> rfl
  have a := f.1
  rw [At,l] at a
  rw [show 20=17+3 by decide,steps_add]
  change drop (steps (steps x 17) 3) (n+17) 0=_
  rw [Repeat.before,a]
  have q := fillLocalMany (x:=drop (steps x 17) (n+17))
    (y:=(present (signal c (i==0))).testBit) w (three c (i==0)) 0 (by decide)
  rw [q,Repeat.many_ok]
  cases c <;> cases (i==0) <;> decide +kernel

theorem tracePin (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) (l : j≤i) :
    steps x (12*j+8) (n+17)=false ∧
    steps x (12*j+17) (n+17)=(c || !(i==j)) ∧
    steps x (12*j+20) (n+17)=(i==j) := by
  have g := visit hn h p l
  refine ⟨g.1,g.2,?_⟩
  rw [show i=j+(i-j) by omega] at h
  have d : drop (steps x (12*j)) n=slot true (fillTrace (stack j) s) := by
    rw [Repeat.before,show trace _ _ _=stack j from h.pulses.split.1,p,shift]
  rw [steps_add,release hn h.delay d]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

end Field.Write.Gate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGatePath

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One-site diagnostic for the later write. Complement the
generated value only at tick seventeen. The following marker
and count are both determined by the new bit.
-/

namespace Field.Write.Gate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d z : Bool}

def place (x : Tape) (n : Nat) (v : Bool) :=
  RingScan.replace (steps x 17) (n+17) v

private theorem change (w : Window x (n+17) 17 (present b).testBit) :
    Window (RingScan.replace x (n+17) (!b)) (n+17) 17 (altered b).testBit := by
  have e (v : Bool) (r : Fin 17) :
      (if r.val=0 then !v else (present v).testBit r.val)=(altered v).testBit r.val := by
    decide +revert +kernel
  intro j l
  simp only [RingScan.replace,show (n+17+j=n+17)=(j=0) by simp,w _ l]
  exact e b ⟨j,l⟩

theorem mid (hn : 2≤n) (h : Future x n (firstTrace c z)) (p : drop x n=load true s) :
    let y := steps (place x n (!signal c z)) 7
    Mark y (n+34) (marker (signal c z)) ∧ drop y (n+34)=fillTrace (stack 2) s := by
  obtain ⟨v,g,t⟩ := arrive hn h p
  let y := place x n (!signal c z)
  have e : ∀r<n+17,steps x 17 r=y r := fun _ l => (if_neg (Nat.ne_of_lt l)).symm
  have f := Race.Guard.agree (by omega) v e
  have l : 4≤(rest c z).length := by cases c <;> cases z <;> decide
  have a := emitted c z
  rw [past_irrelevant l _ _ _ (trace y (n+17) 4)] at a
  have m := examine_ok (l:=15) (by omega) (change g) rfl f a
  rw [Nat.add_assoc] at m
  obtain ⟨u,r⟩ := Live.split m
  have k : drop y (n+34)=fillTrace prior s := by
    rw [←t]
    funext j
    rw [drop,drop]
    exact if_neg (by omega : n+34+j≠n+17)
  change trace (steps y 7) (n+34) 7=remain at u
  refine ⟨⟨r⟩,?_⟩
  change drop (steps y 7) (n+34)=_
  rw [Repeat.before,u,k,←fill_append]
  rfl

theorem trial (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) :
    let b := signal c (i==0)
    let y := steps (place x n (!b)) 79
    Running y (n+152) b.toNat (!b) ∧
      drop y (n+152)=fillTrace (stack 8) s := by
  obtain ⟨g,t⟩ := mid (s:=prefixTape suffix s) hn (headTrace h) p
  rw [shiftStock] at t
  obtain ⟨u,r⟩ := packet (forward (signal c (i==0))) (by omega) g t
  have w := Field.endStock t
  have l : n+34+width suffix=n+152 := by rw [Nat.add_assoc];rfl
  rw [l] at u r w
  let b := signal c (i==0)
  let z := steps (place x n (!b)) 7
  have a : Running z (n+152) (6+b.toNat) (!b) := ⟨u,r⟩
  have d : trace (steps z 72) (n+152) 72=stack 6 := a.pulses.split.1
  have e : drop (steps z 72) (n+152)=fillTrace (stack 8) s := by
    rw [Repeat.before,d,w,←fill_append]
    rfl
  dsimp only
  rw [show 79=7+72 by decide,steps_add]
  exact ⟨a.delay,e⟩

end Field.Write.Gate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

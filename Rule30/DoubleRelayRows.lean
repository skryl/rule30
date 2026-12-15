import Rule30.DoubleRelayCore

/-!
The left clock is common even in the comparison experiments. Above
the command bits, only the input cell at site 10 changes. At the end
of the two commands the whole left half-line returns to the Decade
clock for every choice of the two control levels.
-/
namespace Rule30.Double.Relay
open Rotor Rotor.Front.Pair.Compass
open Switch (Strip)
open Four.Signed (alarm)

def base := world (last false false false) (-128)
def launch (a : Bool) := if a then Switch.flip base 10 else base

theorem independent :
    launch true=Switch.flip (launch false) 10 := rfl

private def west : Nat := 0xaac3d34f577d8a36b71e92bdf56c059c
def endWord (w : Nat) := (w <<< 128) ||| west
private def wide (a : Bool) := (input a <<< 128) ||| 0x70beb10be558e5ec80c75c65254bb5b1

private theorem pattern : ∀ i : Fin 128,
    Quick.Decade.ground 0 (127-i.val)=west.testBit i.val := by
  decide +kernel

theorem end_strip (w : Nat) : Strip (seed w) (-128) (endWord w) := by
  intro i
  rw [endWord,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases small : i<128
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.false_or,
        show -128+(i:Int)= -1-↑(127-i:Nat) by omega,seed.west]
    exact pattern ⟨i,small⟩
  have b : west.testBit i=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show west<2^128 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [b,Bool.or_false,decide_eq_true (by omega),Bool.true_and,
      show -128+(i:Int)=↑(i-128:Nat) by omega,seed.low]

theorem flipped {x : Row} {j : Int} {w : Nat} (h : Strip x j w) (i : Nat) :
    Strip (Switch.flip x (j+i)) j (w ^^^ 2^i) := by
  intro k
  rw [Switch.flip,h,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : k=i
  · subst k;simp
  simp [Ne.symm e,show j+(k:Int)≠j+i by omega]

set_option maxRecDepth 4000

private theorem big : Strip base (-256) (wide false) := by
  obtain ⟨w,h⟩ := world.strip (last false false false) (-128) (-256)
  have e := strip_after h 128
  rw [world.after,show (-128:Int)+↑(128:Nat)=0 by decide,world.zero,
      show (-256:Int)+↑(128:Nat)= -128 by decide] at e
  have w0 := strip_unique e (end_strip _)
  have eq : power 128 (wide false)=endWord (last false false false) := by decide +kernel
  rw [← eq] at w0
  rw [power_inj w0] at h
  exact h

private theorem big_input (a : Bool) : Strip (launch a) (-256) (wide a) := by
  cases a
  · exact big
  rw [show wide true=wide false ^^^ 2^266 by decide +kernel]
  exact flipped big 266

theorem ready (a : Bool) : Strip (launch a) (-128) (input a) := by
  rw [show input a=wide a >>> 128 by cases a <;> decide +kernel]
  exact drop (big_input a) 128

theorem above (a : Bool) : Strip (launch a) 0 (head a) := by
  rw [show head a=input a >>> 128 by cases a <;> decide +kernel]
  exact drop (ready a) 128

theorem before {x y : Row} {p : Int} (h : ∀ i<p, x i=y i)
    (r : Bool) (bound : p≤10) :
    ∀ i<p-64, turn x r i=run y 64 i := by
  intro i hi
  change run (Pulse.drive x r) 63 i=run y (1+63) i
  rw [run_add]
  apply light_cone
  intro j _ hj
  rw [Pulse.drive,if_neg (by omega)]
  change run x 1 j=run y 1 j
  apply light_cone
  intro l _ hl
  exact h l (by omega)

private theorem returning (a r s : Bool) :
    advance 192 (advance 256 (wide a) r) s=endWord (last a r s) := by
  decide +revert +kernel

theorem terminal (a r s : Bool) :
    turn (turn (launch a) r) s=seed (last a r s) := by
  have q : ∀ i<10, launch a i=base i := by
    intro i hi
    cases a
    · rfl
    exact if_neg (by omega)
  have left := before (before q r (by decide)) s (by decide)
  rw [← run_add,base,world.after,show (-128:Int)+↑(64+64:Nat)=0 by decide,world.zero] at left
  have e : Strip (turn (turn (launch a) r) s) (-128)
      (advance 192 (advance 256 (wide a) r) s) :=
    moved (m:=192) (moved (m:=256) (big_input a) r) s
  rw [returning] at e
  funext i
  by_cases h : i< -128
  · rw [left i (by omega)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
    rw [seed.west,seed.west]
  have u := (e (i+128).toNat).trans (end_strip _ _).symm
  rwa [show -128+↑(i+128).toNat=i by omega] at u

/-- In the ordinary orbit each of the two debits is exactly the
level of the preceding joint test, with no edits. -/
theorem gates (a : Bool) :
    run (launch a) 1 9=a ∧ run (launch a) 65 9=a ∧
    run (launch a) 64=turn (launch a) a ∧
    run (launch a) 128=seed (last a a a) := by
  obtain ⟨f,g,_⟩ := measure (ready a) a a
  have b : run (launch a) 1 9=a := (f.gate rfl).trans (by cases a <;> decide)
  have c : run (turn (launch a) a) 1 9=a := (g.gate rfl).trans (by cases a <;> decide)
  have m := ordinary (launch a)
  rw [b] at m
  have n := ordinary (turn (launch a) a)
  rw [c] at n
  refine ⟨b,?_,m.symm,?_⟩
  · rw [show 65=64+1 by decide,run_add,← m,c]
  rw [show 128=64+64 by decide,run_add,← m,← n,terminal]

/-- An inverse in the finite right sections identifies the single-cell
pair with the signed trajectories of their two terminal words. -/
theorem epoch (a : Bool) : launch a=world (last a a a) (-128) := by
  funext i
  let j := min i 10
  have strip : ∃ w, Strip (launch a) j w := by
    obtain ⟨w,h⟩ := world.strip (last false false false) (-128) j
    cases a
    · exact ⟨w,h⟩
    have e := flipped h (10-j).toNat
    rw [show j+↑(10-j).toNat=10 by unfold j;omega] at e
    exact ⟨_,e⟩
  obtain ⟨u,h⟩ := strip
  obtain ⟨v,e⟩ := world.strip (last a a a) (-128) j
  have l := strip_after h 128
  have r := strip_after e 128
  rw [(gates a).2.2.2] at l
  rw [world.after,show (-128:Int)+↑(128:Nat)=0 by decide,world.zero] at r
  rw [power_inj (strip_unique l r)] at h
  have f := (h (i-j).toNat).trans (e _).symm
  rwa [show j+↑(i-j).toNat=i by unfold j;omega] at f

/-- Two low ones start a silent clock, whether or not the word is marked. -/
theorem seed_quiet {w : Nat} (first : w.testBit 0=true ∧ w.testBit 1=true)
    {t : Nat} (ht : 0<t) : Report (run (seed w) t) 0 := by
  apply Report.absent
  have h : Quick.Ready w := by simp [Quick.Ready,first]
  obtain ⟨n,u,lo,hi,rfl⟩ : ∃ n u : Nat, 0<u ∧ u≤10 ∧ t=10*n+u :=
    ⟨(t-1)/10,(t-1)%10+1,by omega,by omega,by omega⟩
  have c : (Quick.Decade.round w n).testBit 0=true ∧
      (Quick.Decade.round w n).testBit 1=true := by
    cases n with
    | zero => exact first
    | succ n =>
      have g := Quick.Decade.claim (Quick.Decade.stable h n)
      exact ⟨g.2.1,g.2.2.1⟩
  intro hit
  apply Four.Signed.Marker.absent c.1 c.2 lo hi
  intro i hi'
  have e : run (seed w) (10*n+u) i=(167:Nat).testBit i :=
    (Four.Signed.alarm.iff _).mp hit i hi'
  rw [show run (seed w) (10*n+u) i=run (Quick.Decade.row w) (10*n+u) (↑i+1)
    from Switch.translate _ _ _ _,Quick.Decade.phase h n u hi,show (i:Int)+1=1+i by omega,
    Quick.Decade.east] at e
  exact e

/-- For all eight runs the last marker decision is final. -/
theorem silent (a r s : Bool) {t : Nat} (ht : 0<t) :
    Report (run (turn (turn (launch a) r) s) t) 0 := by
  rw [terminal]
  apply seed_quiet _ ht
  cases a <;> cases r <;> cases s <;> decide +kernel

end Rule30.Double.Relay

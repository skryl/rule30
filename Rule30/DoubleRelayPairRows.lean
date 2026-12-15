import Rule30.DoubleRelayPairCore

/-!
The C=1 and C=2 starts are a single-cell pair on their complete
infinite rows. All eight terminal rows agree on the entire left
clock. No diagnostic run has another marker after the second update.
-/
namespace Rule30.Double.Relay.Pair
open Rotor.Front.Pair.Compass
open Switch (Strip)

def launch (a : Bool) := world (last a true a) (-128)
private def wide (a : Bool) := (input a <<< 128) ||| 0xaa01af8e69ee185db726371887afcebf

set_option maxRecDepth 4000

variable (a : Bool)

private theorem large : Strip (launch a) (-256) (wide a) := by
  obtain ⟨w,h⟩ := world.strip (last a true a) (-128) (-256)
  have e := strip_after h 128
  rw [world.after,show (-128:Int)+↑(128:Nat)=0 by decide,world.zero,
      show (-256:Int)+↑(128:Nat)= -128 by decide] at e
  have g := strip_unique e (end_strip _)
  rw [← show power 128 (wide a)=endWord (last a true a) by cases a <;> decide +kernel] at g
  rwa [power_inj g] at h

theorem ready : Strip (launch a) (-128) (input a) := by
  rw [show input a=wide a >>> 128 by cases a <;> decide +kernel]
  exact drop (large a) 128

theorem above : Strip (launch a) 0 (head a) := by
  rw [show head a=input a >>> 128 by cases a <;> decide +kernel]
  exact drop (ready a) 128

private theorem gates_of {x : Row} (h : Strip x (-128) (input a)) :
    run x 1 9=true ∧ run x 65 9=a ∧
    run x 64=turn x true ∧ run x 128=turn (turn x true) a := by
  have b := (control h true a).1
  have c : run (turn x true) 1 9=a := (recycle h true).1.trans (by cases a <;> decide)
  have p := ordinary x
  have q := ordinary (turn x true)
  rw [b] at p
  rw [c] at q
  refine ⟨b,?_,p.symm,?_⟩
  · rw [show 65=64+1 by decide,run_add,← p,c]
  rw [show 128=64+64 by decide,run_add,← p,q]

theorem gates : run (launch a) 1 9=true ∧ run (launch a) 65 9=a ∧
    run (launch a) 64=turn (launch a) true ∧
    run (launch a) 128=turn (turn (launch a) true) a :=
  gates_of a (ready a)

private theorem returning (a r s : Bool) :
    advance 192 (advance 256 (wide a) r) s=endWord (last a r s) := by
  decide +revert +kernel

private theorem terminal_of {x : Row} {b : Bool} (h : Strip x (-256) (wide a))
    (q : ∀ i<(10:Int), x i=launch b i) (r s : Bool) :
    turn (turn x r) s=seed (last a r s) := by
  have left := before (before q r (by decide)) s (by decide)
  rw [← run_add,launch,world.after,show (-128:Int)+↑(64+64:Nat)=0 by decide,world.zero] at left
  have e : Strip (turn (turn x r) s) (-128)
      (advance 192 (advance 256 (wide a) r) s) :=
    moved (m:=192) (moved (m:=256) h r) s
  rw [returning] at e
  funext i
  by_cases h : i< -128
  · rw [left i (by omega)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
    rw [seed.west,seed.west]
  have u := (e (i+128).toNat).trans (end_strip _ _).symm
  rwa [show -128+↑(i+128).toNat=i by omega] at u

theorem terminal (r s : Bool) :
    turn (turn (launch a) r) s=seed (last a r s) :=
  terminal_of a (b:=a) (large a) (fun _ _ => rfl) r s

theorem silent (r s : Bool) {t : Nat} (ht : 0<t) :
    Report (run (turn (turn (launch a) r) s) t) 0 := by
  rw [terminal]
  apply seed_quiet _ ht
  cases a <;> cases r <;> cases s <;> decide +kernel

/-- The first input takes C=1. Flipping only the parity wire gives
the second, with C=2. No clock or program cells are changed. -/
theorem independent : launch true=Switch.flip (launch false) 18 := by
  let y := Switch.flip (launch false) 18
  have h : Strip y (-256) (wide true) := by
    rw [show wide true=wide false ^^^ 2^274 by decide +kernel]
    exact flipped (large false) 274
  have p : ∀ i<(10:Int), y i=launch false i := by
    intro i hi
    exact if_neg (by omega)
  have f : Strip y (-128) (input true) := by
    rw [show input true=wide true >>> 128 by decide +kernel]
    exact drop h 128
  have end_y : run y 128=seed (last true true true) := by
    rw [(gates_of true f).2.2.2]
    exact terminal_of true h p true true
  funext i
  let j := min i 18
  obtain ⟨u,g⟩ := world.strip (last true true true) (-128) j
  obtain ⟨v,k⟩ := world.strip (last false true false) (-128) j
  have w := flipped k (18-j).toNat
  rw [show j+↑(18-j).toNat=18 by unfold j;omega] at w
  change Strip y j _ at w
  have r := strip_after g 128
  have s := strip_after w 128
  rw [end_y] at s
  rw [world.after,show (-128:Int)+↑(128:Nat)=0 by decide,world.zero] at r
  rw [power_inj (strip_unique r s)] at g
  have z := (g (i-j).toNat).trans (w _).symm
  rwa [show j+↑(i-j).toNat=i by unfold j;omega] at z

/-- On C=1 the first output is essential to the next joint-zero
event. Withhold that one debit and the event disappears. -/
theorem switch :
    both.fires (run (launch false) 64) ∧
    ¬both.fires (turn (launch false) false) ∧
    run (launch false) 65 9=false ∧ run (turn (launch false) false) 1 9=true ∧
    amount (run (launch false) 128)=0 ∧ amount (run (turn (launch false) false) 64)=0 := by
  have e := control (ready false) true false
  have g := control (ready false) false true
  have f := recycle (ready false) false
  rw [(gates false).2.2.1,(gates false).2.2.2,(gates false).2.1,e.2.2.2.2.2.1,
    g.2.2.2.2.2.1,f.1,e.2.2.2.2.1,e.2.2.1,e.2.1,f.2,g.2.2.1,g.2.1]
  decide

end Rule30.Double.Relay.Pair

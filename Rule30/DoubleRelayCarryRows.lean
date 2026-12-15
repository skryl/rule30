import Rule30.DoubleRelayCarryCore

/-!
A single initial parity cell distinguishes the two carry programs.
The common negative half-line is restored at tick 256 even with
either gate level forced at both later station visits.
-/
namespace Rule30.Double.Relay.Carry
open Rotor Rotor.Front.Pair.Compass
open Switch (Strip)

def launch (a : Bool) := world (finalWord a a true) (-256)

private def west : Nat := 0xaac3d34f577d8a36b71e92bdf56c059c6bf62e75587a69eaefb146d6e3d257be
private def ending (w : Nat) := (w <<< 256) ||| west
private def wide (a : Bool) := (input a <<< 256) |||
  0x1af615a4823643c6bcb697cfb75dd45be2e7e16890bc80ed6579b1928b57613d

private theorem pattern : ∀ i : Fin 256,
    Quick.Decade.ground 0 (255-i.val)=west.testBit i.val := by
  decide +kernel

private theorem end_strip (w : Nat) : Strip (seed w) (-256) (ending w) := by
  intro i
  rw [ending,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases small : i<256
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.false_or,
        show -256+(i:Int)= -1-↑(255-i:Nat) by omega,seed.west]
    exact pattern ⟨i,small⟩
  have b : west.testBit i=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show west<2^256 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [b,Bool.or_false,decide_eq_true (by omega),Bool.true_and,
      show -256+(i:Int)=↑(i-256:Nat) by omega,seed.low]

set_option maxRecDepth 6000

variable (a : Bool)

private theorem large : Strip (launch a) (-512) (wide a) := by
  obtain ⟨w,h⟩ := world.strip (finalWord a a true) (-256) (-512)
  have e := strip_after h 256
  rw [world.after,show (-256:Int)+↑(256:Nat)=0 by decide,world.zero,
      show (-512:Int)+↑(256:Nat)= -256 by decide] at e
  have g := strip_unique e (end_strip _)
  rw [← show power 256 (wide a)=ending (finalWord a a true) by cases a <;> decide +kernel] at g
  rwa [power_inj g] at h

theorem ready : Strip (launch a) (-256) (input a) := by
  rw [show input a=wide a >>> 256 by cases a <;> decide +kernel]
  exact drop (large a) 256

private theorem returning (a s u : Bool) :
    advance 320 (power 64 (advance 448 (power 64 (wide a)) s)) (s || u)=
      ending (finalWord a s u) := by
  decide +revert +kernel

private theorem left64 {x y : Row} {p : Int} (h : ∀ i<p, x i=y i) :
    ∀ i<p-64, run x 64 i=run y 64 i := by
  intro i hi
  apply light_cone
  intro j _ hj
  exact h j (by omega)

private theorem terminal_of {x : Row} {b : Bool} (h : Strip x (-512) (wide a))
    (q : ∀ i<(18:Int), x i=launch b i) (s u : Bool) :
    result x s u=seed (finalWord a s u) := by
  have l := before (left64 (before (left64 q) s (by decide))) (s || u) (by decide)
  rw [← run_add,← run_add,← run_add,launch,world.after,
    show (-256:Int)+↑(64+64+64+64:Nat)=0 by decide,world.zero] at l
  have e : Strip (result x s u) (-256)
      (advance 320 (power 64 (advance 448 (power 64 (wide a)) s)) (s || u)) :=
    moved (m:=320) (strip_after (moved (m:=448) (strip_after h 64) s) 64) _
  rw [returning] at e
  funext i
  by_cases g : i< -256
  · rw [result,routed,latched,l i (by omega)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
    rw [seed.west,seed.west]
  have z := (e (i+256).toNat).trans (end_strip _ _).symm
  rwa [show -256+↑(i+256).toNat=i by omega] at z

theorem terminal (s u : Bool) : result (launch a) s u=seed (finalWord a s u) :=
  terminal_of a (b:=a) (large a) (fun _ _ => rfl) s u

theorem silent (s u : Bool) {t : Nat} (ht : 0<t) :
    Report (run (result (launch a) s u) t) 0 := by
  rw [terminal]
  apply seed_quiet _ ht
  cases a <;> cases s <;> cases u <;> decide +kernel

theorem independent : launch true=Switch.flip (launch false) 18 := by
  let y := Switch.flip (launch false) 18
  have h : Strip y (-512) (wide true) := by
    rw [show wide true=wide false ^^^ 2^530 by decide +kernel]
    exact flipped (large false) 530
  have p : ∀ i<(18:Int), y i=launch false i := by
    intro i hi
    exact if_neg (by omega)
  have f : Strip y (-256) (input true) := by
    rw [show input true=wide true >>> 256 by decide +kernel]
    exact drop h 256
  have end_y : run y 256=seed (finalWord true true true) := by
    rw [(ordinary f).2.2.2.2.2]
    exact terminal_of true h p true true
  funext i
  let j := min i 18
  obtain ⟨u,g⟩ := world.strip (finalWord true true true) (-256) j
  obtain ⟨v,k⟩ := world.strip (finalWord false false true) (-256) j
  have w := flipped k (18-j).toNat
  rw [show j+↑(18-j).toNat=18 by unfold j;omega] at w
  change Strip y j _ at w
  have r := strip_after g 256
  have s := strip_after w 256
  rw [end_y] at s
  rw [world.after,show (-256:Int)+↑(256:Nat)=0 by decide,world.zero] at r
  rw [power_inj (strip_unique r s)] at g
  have z := (g (i-j).toNat).trans (w _).symm
  rwa [show j+↑(i-j).toNat=i by unfold j;omega] at z

private theorem clear (a s u : Bool) : ∀ k : Fin 63,
    (power (1+k.val) (second a s) >>> (127-k.val))%512≠167 ∧
    (power k.val (patch 64 (returnWord a s) (s || u)) >>> (63-k.val))%512≠167 := by
  decide +revert +kernel

theorem drive {x : Row} {r : Bool} (e : run x 1 9=r) : Pulse.drive x r=run x 1 := by
  funext j
  by_cases b : j=9
  · subst j;exact e.symm
  rw [Pulse.drive,if_neg b];rfl

theorem between (s u : Bool) (k : Nat) (hk : k<63) :
    Report (run (launch a) (1+k)) 0 ∧
    Report (run (Pulse.drive (run (launch a) 64) s) k) 0 ∧
    Report (run (latched (launch a) s) (1+k)) 0 ∧
    Report (run (Pulse.drive (routed (launch a) s) (s || u)) k) 0 := by
  have h := ready a
  have e := Pair.between (pair h) true s k hk
  have b := (ordinary h).1
  have f := Relay.ordinary (launch a)
  rw [b] at f
  rw [drive b,← run_add,f] at e
  have p := drop (strip_after (stage2 h s) (1+k)) (127-k)
  have g := drop (strip_after (driven (m:=64) (stage3 h s) (s || u)) k) (63-k)
  rw [show -128+↑(1+k:Nat)+↑(127-k:Nat)=0 by omega] at p
  rw [show (1:Int)-↑(64:Nat)+↑k+↑(63-k:Nat)=0 by omega] at g
  refine ⟨e.1,e.2,Report.absent ?_,Report.absent ?_⟩
  · rw [alarm_word p]
    exact (clear a s u ⟨k,hk⟩).1
  rw [alarm_word g]
  exact (clear a s u ⟨k,hk⟩).2

end Rule30.Double.Relay.Carry

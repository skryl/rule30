import Rule30.WatchHeadCanalLatchRegister

/-! The final site and the entire higher suffix can be replaced
freely at the second date. A real gate chooses to ignore, use,
or reject the bit, according to the already present register. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Center.Reverse (word)
open Center (word_bit)
open Dual.Guard (move Pass)
set_option maxRecDepth 4500

variable {t : Nat} {y : Row} {a b e : Bool}

theorem acted (w : Below t y) (g : register y (lateSite t)=bytes a b e) :
    word (run y 4) (point t-8) 9=256*(output y (lateSite t)).toNat := by
  have p := move y (lateSite t-16) 4 (n:=9) (w:=17) (by decide)
  rw [show lateSite t-16+↑(4:Nat)=point t-8 by unfold lateSite;omega,w.value,g] at p
  rw [p,(states g).2.2]
  cases a <;> cases b <;> cases e <;> cases y (lateSite t) <;> decide +kernel

theorem through (w : Below t y) (g : register y (lateSite t)=bytes a b e) :
    (∀i<point t,run y 4 i=run (pad t) 8 i) ∧
    run y 4 (point t)=output y (lateSite t) := by
  have s := acted w g
  constructor
  · intro i l
    by_cases h : i<point t-8
    · rw [show 8=4+4 from rfl,run_add]
      exact (Sluice.ordinary y (lateSite t-8) 4).west (x:=run (pad t) 4) w 4
        (by decide) i (by unfold lateSite;omega)
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=point t-8+↑j := ⟨(i-(point t-8)).toNat,by omega⟩
    rw [clear t _ (by omega) l,←word_bit (run y 4) (point t-8) (show j<9 by omega),s]
    cases output y (lateSite t)
    · simp
    rw [Bool.toNat_true,Nat.mul_one,show 256=2^8 from rfl,Nat.testBit_two_pow,decide_eq_false (by omega)]
  have q := word_bit (run y 4) (point t-8) (show 8<9 by decide)
  rw [s,show point t-8+↑(8:Nat)=point t by omega] at q
  rw [←q]
  cases output y (lateSite t) <;> decide

theorem responds (w : Below t y) (g : register y (lateSite t)=bytes a b e) :
    Pass t y 8 (output y (lateSite t)) := by
  obtain ⟨h,k⟩ := through w g
  have c := Sluice.ordinary (run y 4) (point t) 4
  unfold Pass
  rw [show 8=4+4 from rfl,run_add]
  constructor
  · apply Flare.Key.preserved (Flare.Key.opens (line t) 12 (Oscillator.count t) true)
    intro i hi
    change i<Oscillator.pin t at hi
    have z := c.west (x:=run (pad t) 8) h 4 (by decide) i (by unfold point;omega)
    rw [←run_add] at z
    exact z
  have z := c.transmit (x:=run (pad t) 8) h (clear t)
  rw [show point t-↑(4:Nat)=Oscillator.pin t by unfold point;omega,run] at z
  exact z.trans k

variable (n : Nat) (a b e f : Bool)

theorem atPort :
    register (stage n a b e f) (lateSite (T n))=bytes a b e :=
  seen (t:=T n) (sameWest n a b) (window n a b) e f

theorem western : Below (T n) (stage n a b e f) :=
  below (t:=T n) (sameWest n a b) e f

theorem replace {z : Row} (h : ∀i<lateSite (T n),z i=stage n a b e false i) :
    Pass (T n) z 8 (b && !e && (a || z (lateSite (T n)))) := by
  have s : Below (T n) z := fun i g =>
    (h i (by omega)).trans (western n a b e false i g)
  have p : register z (lateSite (T n))=bytes a b e := by
    rw [←atPort n a b e false,register,register]
    exact Dual.Guard.same (fun i _ l => h i (by omega))
  rw [←(states p).2.2]
  exact responds s p

theorem free {z : Row} (h : ∀i<lateSite (T n),z i=stage n a b e false i) :
    let v := b && !e && (a || z (lateSite (T n)))
    (Flare.Prefix.alarm.eventually z ↔ v=true) ∧
    ((∃j,Flare.Column.Heartbeat.lost z j) ↔ v=true) ∧
    (v=false → Dual.Guard.Silent z (date n false)) := by
  have p := replace n a b e h
  obtain ⟨u,v⟩ := reportsPass p (by unfold T;omega)
  refine ⟨u,v,?_⟩
  intro q
  rw [q] at p
  exact p.silent (by rw [late,T])

end Rule30.Cable.Latch

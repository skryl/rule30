import Rule30.WatchHeadCanalDockSeedSpace
import Rule30.WatchHeadCanalDockTagLock

/-! Distinct phase-one contacts on the two silent columns and the
second-generation trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space
open Compass.Pulse (Word)
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)

def check (b : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | k+1,z => ((Tag.label ((z>>>(k+2))%2^23)==4)==(k+1==b)) && check b k (Ray.hop z)

theorem scanned {k b z : Nat} (p : check b k z=true) (i : Nat) (l : i<k) :
    Tag.label ((Ray.walk z i >>> (k-i+1))%2^23)=4 ↔ k-i=b := by
  induction k generalizing i z with
  | zero => omega
  | succ k ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq] at p
    cases i with
    | zero =>
      rw [Ray.walk,Nat.sub_zero]
      exact (beq_iff_eq (a:=Tag.label ((z>>>(k+2))%2^23)) (b:=4)).symm.trans
        ((congrArg (fun a => a=true) p.1).to_iff.trans beq_iff_eq)
    | succ i =>
      rw [show Ray.walk z (i+1)=Ray.walk (Ray.hop z) i by
        rw [Nat.add_comm,←add];rfl,Nat.succ_sub_succ]
      exact ih p.2 i (by omega)

theorem read {x : Row} {k b z : Nat} (h : Top x (-↑k) z) (p : check b k z=true)
    (i : Nat) (l : i<k) : Tag.read (run x i)=4 ↔ k-i=b := by
  have a := (h.run i).higher (k-i+1)
  have q : Top (run x i) 1 (Ray.walk z i >>> (k-i+1)) := by
    intro j
    have f := a j
    rw [frame,show -↑k+↑(k-i+1:Nat)+↑j+↑i=(1:Int)+↑j by omega] at f
    exact f
  rw [Tag.top q]
  exact scanned p i l

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem a : check 6335 6415 (seed>>>64)=true := by decide +kernel
private theorem b : check 6399 6415 seed=true := by decide +kernel
private theorem c : check 6320 7090 z10=true := by decide +kernel

theorem at0 (i : Nat) : Tag.read (run initial i)=4 ↔ i=80 := by
  by_cases h : i<6415
  · have p : Top initial (-↑(6415:Nat)) (seed>>>64) := Seed.top.higher 64
    rw [read p a i h]
    omega
  by_cases e : i=6415
  · rw [e,terminal,Tag.top (deck.top.higher 1)]
    decide +kernel
  rw [show i=6415+(i-6416+1) by omega,run_add,terminal,Tag.clear]
  omega

private theorem valid : ∀ p : Fin 13,
    ¬∀ i : Fin 11, ground p.val (63-i.val)=(747:Nat).testBit i.val := by decide +kernel

theorem away {x : Row} {t : Nat} (h : Lower x 0 t) : Tag.read (slide x (-64))≠4 := by
  intro e
  have u := Tag.positive (x:=slide x (-64)) (by rw [e];decide)
  apply valid ⟨t%13,by omega⟩
  intro i
  rw [←u,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Tag.number,
    Plan.Packed.pack_bit,decide_eq_true (by omega : i.val<23),Bool.true_and,
    slide,show (1:Int)+↑i.val+ -64=0-↑(63-i.val:Nat) by omega,h]
  simp only [ground,field,Nat.mod_mod]

theorem at64 (i : Nat) : Tag.read (slide (run initial i) (-64))=4 ↔ i=16 := by
  by_cases h : i<6415
  · rw [←shifted]
    have q : Top (slide initial (-64)) (-↑(6415:Nat)) seed := by
      intro j
      rw [slide,show (-↑(6415:Nat):Int)+↑j+ -64= -6479+↑j by omega,Seed.top]
    rw [read q b i h]
    omega
  have v : Locked (run deck.source (i-6415)) 0 (4+(i-6415)) := by
    generalize i-6415=k
    induction k with
    | zero => exact deck.lock
    | succ k ih => exact ih.step.2
  rw [show i=6415+(i-6415) by omega,run_add,terminal]
  exact iff_of_false (away v.1) (by omega)

theorem at10 (i : Nat) (l : i<7090) : Tag.read (run live.x i)=4 ↔ i=770 := by
  rw [read top10 c i l]
  omega

theorem last : Tag.read (run live.x 7090)≠4 := by
  have p : Top (run live.x 7090) 1 (Ray.walk z10 7090 >>> 1) := (finish top10).higher 1
  rw [Tag.top p]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space

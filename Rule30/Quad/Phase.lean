import Rule30.Quad.Packed
import Rule30.ReturnWave

/-!
The compact controller carries a 26-cell marker at the readout.
Prove that this marker is absent during the exposure and the two
adapter transfers, with no assumption on the right exterior.
-/
namespace Rule30.Quad.Compact
open Station (Ready)
open Packet
open FastReturn (Agree)
open Motion (Left)
open Center.Cycle (Member)

def mark (i : Nat) := Adapter.sensor.testBit (33-i)
def Phase (x : Row) := ∀ i : Nat, i<26 → x (-↑i)=mark i

variable {x : Row} {j : Int} {v : Preload.Bits} {b : Bool}

theorem progress {qs : Motion.Script} {n s : Nat}
    (h : Left x j (Motion.code v qs)) (pos : 0<n)
    (m : Member x j n (Motion.scan n s qs)) (i : Nat) (hi : i≤qs.length) :
    Left (run x i) j (Motion.code v (qs.drop i)) := by
  induction qs generalizing x i with
  | nil => rw [show i=0 by simpa using hi];exact h
  | cons q qs ih =>
    cases i with
    | zero => exact h
    | succ i =>
      rw [Motion.scan,Member,Nat.testBit_and,Bool.and_eq_true] at m
      have e : x j=q.1 := h.head
      rw [←e] at m
      have p := h.next (fun lo => Center.Cycle.mask_ok pos lo m.1)
      rw [show i+1=1+i by omega,run_add,show 1+i=i+1 by omega,List.drop_succ_cons]
      exact ih p (Center.Masks.pre_step _ _ _ _ m.2) i (by simpa using hi)

def blank : Motion.Tape := fun _ => false

private def probeIndex (i : Nat) := (0x41111253010000000000000001010 >>> (4*i)) % 16

set_option maxRecDepth 5000 in
private theorem probeDiff : ∀ i : Fin 35,
    let k := probeIndex i.val
    k<35-i.val ∧
    Motion.code blank (Probe.expose.drop i.val) k ≠ mark k := by decide +kernel

theorem exposing (h : Ready x processor b) (i : Nat) (hi : i<35) : ¬Phase (run x i) := by
  have m := h.left
  rw [←Station.fixed] at m
  have a := progress m (by decide : 0<13) (Motion.restrict h.data (Probe.admissible b)) i (Nat.le_of_lt hi)
  have z := probeDiff ⟨_,hi⟩
  let k := probeIndex i
  have lt : k<35-i := z.1
  have cmp : Agree (Adapter.entry (driver.run plan)) blank 0 := by intro i hi;omega
  have eq := (cmp.code_of (Probe.expose.drop i)) k (by
    rw [List.length_drop,show Probe.expose.length=35 by rfl];omega)
  intro p
  apply z.2
  have kp := p k (by unfold k probeIndex;omega)
  exact eq.symm.trans ((a k).symm.trans (by simpa using kp))

theorem AtRead.has (h : AtRead x) : Has x (-33) 34 Adapter.sensor := by
  have z : ∀ k, Preload.Before x 1 k (Adapter.entry (driver.run plan)) := fun _ i _ => h i
  exact (Adapter.written (a:=Adapter.sensor) (n:=34) z).1

theorem AtRead.marker (h : AtRead x) : Phase x := by
  intro i hi
  have p := h.has (33-i) (by omega)
  rw [show (-33:Int)+↑(33-i)= -↑i by omega] at p
  exact p.symm

private def entryIndex (i : Nat) := (0x941cc520c62 >>> (5*(i-1))) % 32

private theorem entryDiff : ∀ i : Fin 10, 0<i.val →
    let k := entryIndex i.val
    k<26 ∧ k+i.val≤33 ∧ 33-i.val-k<34-2*i.val ∧
    (evolve Adapter.sensor i.val).testBit (33-i.val-k) ≠ mark k := by decide +kernel

theorem entering (h : AtRead x) (i : Nat) (pos : 0<i) (le : i<10) : ¬Phase (run x i) := by
  let k := entryIndex i
  obtain ⟨a,b,c,d⟩ := entryDiff ⟨_,le⟩ pos
  have m : k+i≤33 := b
  have z := h.has.after (m:=34-2*i) i (by omega)
  intro p
  apply d
  rw [z (33-i-k) c,show (-33:Int)+↑i+↑(33-i-k)= -↑k by omega]
  exact p _ a

private def exitIndex (b : Bool) (i : Nat) :=
  ((if b then 0x138c9f06b18b5a10629c87 else 0x138c9f06b1ea4a0e629082) >>> (5*i)) % 32

private theorem exitDiff : ∀ b : Bool, ∀ i : Fin 17,
    let k := exitIndex b i.val
    k<26 ∧ k+i.val≤37 ∧ 37-i.val-k<36-2*i.val ∧
    (evolve (wordOf b) i.val).testBit (37-i.val-k) ≠ mark k := by decide +kernel

theorem exiting (h : Loop.Live x (-23) (Adapter.sample b) (driver.run plan))
    (i : Nat) (le : i<17) : ¬Phase (run x i) := by
  have e : driver.run plan = Adapter.write body 14
      (Preload.rewind (wordOf false) 17 plan) := by
    funext n
    rw [driver,FiniteDriver.Machine.combine,BranchLoop.rewind_run,
      FiniteDriver.Machine.delay_ok,Adapter.write]
  rw [e] at h
  obtain ⟨m,_⟩ := Adapter.written (a:=body) (n:=14) h.strip
  have source : Has x (-37) 36 (wordOf b) :=
    m.append (m:=22) (b:=state (Adapter.sample b))
      (by rw [show (-23:Int)-↑(14:Nat)+↑(14:Nat)= -23 by omega];exact h.state)
  let k := exitIndex b i
  obtain ⟨a,r,c,d⟩ := exitDiff b ⟨_,le⟩
  have lt : k+i≤37 := r
  have z := source.after (m:=36-2*i) i (by omega)
  intro p
  apply d
  rw [z (37-i-k) c,show (-37:Int)+↑i+↑(37-i-k)= -↑k by omega]
  exact p _ a

end Rule30.Quad.Compact

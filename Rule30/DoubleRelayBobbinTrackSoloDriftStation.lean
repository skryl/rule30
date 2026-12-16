import Rule30.DoubleRelayBobbinTrackSoloDriftHear

/-! Start from an unknown point during preparation or transmission. The easternmost high arms the same physical column that carries timing and data. A contrary generated bit permanently disarms all later reports. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Locator.Probe (beginAt begin_iff)
open Origin (Tip place evolve)

def seed (p : CTS.Program) (d : Nat) (w : Word) :=
  place (Locator.Probe.seed p w) (-↑(wait p d))

def release (p : CTS.Program) (d : Nat) (w : Word) := Queue.stamp p w+wait p d

theorem planted (p : CTS.Program) (d : Nat) (w : Word) :
    run (seed p d w) (Queue.stamp p w)=row p d w := by
  rw [seed,evolve,Locator.Probe.arrived]
  funext i
  rw [row,field,field,place,place,place,offset]
  congr 1
  omega

theorem tip (p : CTS.Program) (d : Nat) (w : Word) (t : Nat) :
    Tip (run (seed p d w) t) (-↑(release p d w)+↑t) := by
  have h := Locator.Probe.edge p w t
  rw [release,seed,evolve]
  constructor
  · rw [place,show -(↑(Queue.stamp p w+wait p d:Nat):Int)+↑t- -↑(wait p d)=
      -↑(Queue.stamp p w)+↑t by omega]
    exact h.1
  exact fun i e => h.2 _ (by omega)

variable {p : CTS.Program} {d n s B i : Nat} {w v P : Word} {f : End.Code} {D : Column}
local notation "T" => release p d w
local notation "Y" => run (seed p d w) s
local notation "RX" => column Y

theorem armed (h : s≤T) :
    beginAt RX (T-s)=true ∧ (fun j => (RX) (T-s+j))=seen p d w := by
  constructor
  · rw [begin_iff]
    constructor
    · have u := (tip p d w T).1
      rw [show -(↑(T):Int)+↑(T)=0 by omega] at u
      rw [column,←run_add,Nat.add_sub_of_le h]
      exact u
    intro j l
    rw [column,←run_add]
    exact (tip p d w (s+j)).2 _ (by omega)
  funext j
  rw [column,←run_add,←Nat.add_assoc,Nat.add_sub_of_le h,release,run_add,run_add,planted]
  rfl

theorem exact_cut (b : Allowed d) (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (h : s≤T) (l : w.length≤i)
    (u : ∀k<T-s+data p i,D k=(RX) k) (v : D (T-s+data p i)≠(RX) (T-s+data p i)) (B : Nat) :
    hear p f D B=true ↔ B<T-s+data p i ∧ hear p f RX B=true := by
  by_cases k : B<T-s+data p i
  · rw [causal (C:=D) (D:=RX) (B:=B) (fun j z => u j (by omega)),and_iff_right k]
  obtain ⟨m,o⟩ := armed h
  have j : T-s<T-s+data p i :=
    Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt (bound p (east p) i).1)
  have m' : beginAt D (T-s)=true := by
    have q := begin_iff.mp m
    rw [begin_iff,u _ j]
    exact ⟨q.1,fun z x => (u z (Nat.lt_trans x j)).trans (q.2 z x)⟩
  refine ⟨?_,fun r => False.elim (k r.1)⟩
  intro z
  obtain ⟨n,t,y⟩ := (reload m').mp z
  have r : i≤n := by
    by_cases e : n<i
    · have g : data p n<data p i := later p (east p) e
      omega
    omega
  have x := reject (D:=fun j => D (T-s+j)) b a live l
    (fun j k => (u _ (Nat.add_lt_add_left k _)).trans (congrFun o j))
    (fun r => v (r.trans (congrFun o _).symm)) r
  exact False.elim (Bool.false_ne_true (x.symm.trans y))

theorem active {H : Prop} (b : Allowed d) (e : Latch.Emitter P v H) (l : 1<v.length)
    (a : f.accept (Weave.input v)) (n : Nat) :
    fire (Latch.table P) f (seen (Latch.table P) d (Weave.input v)) n=true ↔
      Latch.Sensor.visible P v n := by
  have r := fun i => (loaded (p:=Latch.table P) b a e.ongoing i).valid
  rw [fire,Bool.and_eq_true,decide_eq_true_eq,and_iff_left (r (n+1)).good]
  constructor
  · exact fun z => ⟨_,(precise l a (r n)).mp ⟨z,rfl⟩⟩
  rintro ⟨t,y⟩
  exact ((precise l a (r n)).mpr y).1

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo

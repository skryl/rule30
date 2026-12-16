import Rule30.DoubleRelayBobbinTrackSoloMoorWindow

/-! One stationary observer, a common western pulse and independent variable data. Silence before arming has input-dependent duration. A live generated signal arrives after emission and interferes with every later report. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Drift (pad change)
variable {u w v P : Word} {p : CTS.Program} {s i : Nat} {f : End.Code}

theorem effect (b : Fits u w) (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (l : w.length≤i) (y : emission p w i .head<arrival p u w i) (g : s≤release p u w) :
    let x := board p u w
    let e := emission p w i .head
    let t := arrival p u w i
    (∀j,change x e t e j≠run x e j ↔ j=↑e-↑t) ∧
    (∀r<t,change x e t r 0=run x r 0) ∧ change x e t t 0≠run x t 0 ∧
    ∀B,hear p f (fun j => change x e t (s+j) 0) B=true ↔
      s+B<t ∧ hear p f (column (run x s)) B=true := by
  intro x e t
  obtain ⟨h,k⟩ := Drift.reaches x (Nat.le_of_lt y)
  refine ⟨Drift.single x e t,h,k,fun B => ?_⟩
  have r := cut (D:=fun j => change x e t (s+j) 0) b a live l g
    (fun j m => by rw [column,←run_add];exact h _ (by unfold arrival;omega))
    (by dsimp only;rw [column,←run_add,←Nat.add_assoc,Nat.add_sub_of_le g];exact k) B
  exact r.trans (and_congr_left' (by unfold t arrival;omega))

theorem distinguish (p : CTS.Program) (a : Fits u w) (b : Fits u v)
    (e : release p u w=release p u v) : w=v := by
  have h := silence p a
  have k := silence p b
  have l := Nat.eq_of_mul_eq_mul_left (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _)
    (show (Queue.panel p).P*Queue.body w=(Queue.panel p).P*Queue.body v by omega)
  rw [←Span.Binary.restored w,l,Span.Binary.restored]

theorem active {H : Prop} (e : Latch.Emitter P v H) (l : 1<v.length)
    (b : Fits u (Weave.input v)) (a : f.accept (Weave.input v)) (n : Nat) :
    notice (Latch.table P) f (seen (Latch.table P) (delay u (Weave.input v)) (Weave.input v)) n=true ↔
      Latch.Sensor.visible P v n := by
  have r := fun i => (loaded (p:=Latch.table P) b a e.ongoing i).valid
  rw [notice,Bool.and_eq_true,decide_eq_true_eq,and_iff_left (r (n+1)).good]
  constructor
  · exact fun z => ⟨_,(precise l a (r n)).mp ⟨z,rfl⟩⟩
  rintro ⟨t,y⟩
  exact ((precise l a (r n)).mpr y).1

namespace Fixed
open Solo.Fixed (decoder accepts)
open Latch.Script (program)
variable {m : Nat} (q : Bobbin.Script.Table m) (c : Bobbin.Script.State m) (u : Word)
local notation "W" => Latch.Script.tape q c
local notation "L" => Latch.Script.word q c
local notation "T" => release program u W
local notation "X" => board program u W

theorem intrinsic (b : Fits u W) (l : s≤T) (B : Nat) :
    hear program decoder (column (run X s)) B=true ↔
      ∃i,s+B=T+data program i ∧ Latch.Sensor.visible Latch.Script.P L i := by
  obtain ⟨a,z⟩ := armed l
  rw [reload a,z]
  apply exists_congr
  intro n
  exact and_congr (by omega) (active (Latch.Script.correct q c)
    (Locator.Probe.long _ _ _) b (accepts q c) n)

theorem machine (b : Fits u W) (l : s≤T) :
    (∃B,hear program decoder (column (run X s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  rw [←(Latch.Script.correct q c).moving]
  constructor
  · rintro ⟨B,k⟩
    obtain ⟨i,_,h⟩ := (intrinsic q c u b l B).mp k
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨T-s+data program i,(intrinsic q c u b l _).mpr ⟨i,by omega,h⟩⟩

theorem recurrent (b : Fits u W) (l : s≤T) :
    (∀k,∃B,k≤B ∧ hear program decoder (column (run X s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  constructor
  · intro h
    obtain ⟨B,_,k⟩ := h 0
    exact (machine q c u b l).mp ⟨B,k⟩
  intro h k
  obtain ⟨i,t,r,_,v⟩ := ((Latch.Script.correct q c).repeated k).mpr h
  have d : i<data program i := (bound program (east program) i).1
  exact ⟨T-s+data program i,by omega,(intrinsic q c u b l _).mpr ⟨i,by omega,t,v⟩⟩

theorem transport {m' h : Nat} (l : (W).length≤m') (a : (W).length≤i) (k : i≤h) :
    let v := pad program m' h u
    let y := board program v W
    let e := emission program W i .head
    let t := arrival program v W i
    Center.Edge y (west program v) ∧ e<t ∧
    (run y e (↑e-↑t)=false ↔ (Retry.tape program W i).head?=some true) ∧
    (∀j,change y e t e j≠run y e j ↔ j=↑e-↑t) ∧
    (∀r<t,change y e t r 0=run y r 0) ∧ change y e t t 0≠run y t 0 ∧
    ∀s≤release program v W,∀B,hear program decoder (fun j => change y e t (s+j) 0) B=true ↔
      s+B<t ∧ hear program decoder (column (run y s)) B=true := by
  intro v y e t
  have b : Fits v W := (room program u h l).1
  have j : e<t := delivered u l k
  have r := fun s g => effect (p:=program) (s:=s) b
    (accepts q c) (Latch.Script.correct q c).ongoing a j g
  obtain ⟨g,z,o,_⟩ := r 0 (Nat.zero_le _)
  exact ⟨edge program b,j,source ..,g,z,o,fun s b => (r s b).2.2.2⟩

end Fixed

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo

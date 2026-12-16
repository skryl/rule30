import Rule30.CopperBellowsCone

/-! Each westbound delivery forces a new report near the original station. Even an arbitrarily late listener gets a complete report before physical time doubles. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Repetition (Broken)
open Chant (links base due stationAt)

variable (q : Socket) (u : Word)

theorem initial :
    Lower (Chant.board q u) 0 (4+(links q-(q.tick+1))) := by
  have g := Coupler.downstream (Chant.wallAt q u) (links q-(q.tick+1))
  have := Chant.reserved q
  intro i
  rw [Chant.board,place,show base q+(0-↑i)=Chant.line q-41*↑(links q-(q.tick+1):Nat)-↑i by
      unfold Chant.base Chant.line;omega,g]

theorem noReport (e : run (Chant.board q u) q.tick (Chant.port q)=false) (t : Nat) :
    ¬ring (Chant.board q u) 0 t :=
  quiet (initial q u) t fun i _ h => Chant.silent q u e i ((atZero _).mpr h)

theorem early (e : run (Chant.board q u) q.tick (Chant.port q)=true) (t : Nat) (l : t+13≤due q) :
    ¬ring (Chant.board q u) 0 t :=
  quiet (initial q u) t fun i a h => (Chant.first q u e).2 i (Nat.lt_of_lt_of_le a l)
    ((atZero _).mpr h)

theorem downstream (e : run (Chant.board q u) q.tick (Chant.port q)=true) (n : Nat) :
    Broken (run (Chant.board q u)) (-↑(41*n:Nat)) (due q+129*n+1) := by
  have p := Chant.panel q u
  have v := Chant.trigger q u
  rw [e] at v
  have z := Chant.reserved q
  have f := (Copper.announce (n:=links q+n) p (Copper.clean p.1 (by omega)) v).2
  unfold Broken Chant.board
  simp only [Copper.translate]
  rw [show base q + -↑(41*n:Nat)=stationAt q-41*↑(links q+n:Nat) by unfold Chant.base;omega,
    show due q+129*n+1=q.tick+1+(72+129*(links q+n))+1 by unfold due;omega]
  exact f

theorem repeatAt (e : run (Chant.board q u) q.tick (Chant.port q)=true) (n : Nat) :
    ∃t,due q+129*n≤t+12 ∧ t+12≤due q+170*n ∧ ring (Chant.board q u) 0 t := by
  obtain ⟨l,g,f,_⟩ := downstream q u e n
  have v : ring (Chant.board q u) (0-↑(41*n:Nat)) (due q+129*n+1-13) :=
    .inr (by rw [Int.zero_sub,Nat.sub_add_cancel l,f,g];decide)
  obtain ⟨t,a,b,c⟩ := reaches v
  exact ⟨t,by omega,by omega,c⟩

theorem first (e : run (Chant.board q u) q.tick (Chant.port q)=true) :
    ring (Chant.board q u) 0 (due q-12) ∧ ∀t,t<due q-12 → ¬ring (Chant.board q u) 0 t := by
  obtain ⟨t,a,b,c⟩ := repeatAt q u e 0
  rw [show due q-12=t by omega]
  exact ⟨c,fun i l => early q u e i (by omega)⟩

theorem doubling (e : run (Chant.board q u) q.tick (Chant.port q)=true) (N : Nat) (l : due q≤N) :
    ∃t,N≤t ∧ t+13<2*N ∧ ring (Chant.board q u) 0 t := by
  obtain ⟨t,a,b,c⟩ := repeatAt q u e ((N+140-due q)/129)
  have g : 331≤due q := by unfold due links;omega
  exact ⟨t,by omega,by omega,c⟩

end Rule30.Copper.Bellows

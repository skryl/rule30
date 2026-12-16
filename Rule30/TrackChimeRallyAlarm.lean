import Rule30.TrackChimeRallyPlace

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! Autonomous westbound motion from the first armed slot.
The physical OR result holds without any restriction on primary
or retry counts. The legal protocol is needed for Latch agreement. -/

open Packet (Has)
open Steer.Motor.Signal (matchAt heard plateQuiet arrives)
variable {x : Row} {j : Int} {s : List Slot} {k : Slot}

theorem At.turn (h : At x j (k::s)) (a : armed k=true) :
    Steer.Present (run x 4) (j+77) false := by
  have p : Has x (j+70) 16 0xcde7 := by
    intro i l
    rw [show j+70+↑i=j+↑(70+i:Nat) by omega,h.head _ (by omega),a,
      if_neg (show 70+i≠438 by omega)]
    exact (by decide +kernel : ∀v : Fin 16,
      (0xcde7:Nat).testBit v.val=(if 70+v.val=78 then true
        else Steer.base (23+↑(70+v.val:Nat)))) ⟨i,l⟩
  have u := p.after (m:=8) 4 (by decide)
  obtain ⟨lo,hi⟩ := (u.replace (m:=3+4) (b:=Plan.Packed.join 1 3 1 8)
    (by decide) (by decide +kernel)).split
  rw [show j+70+↑(4:Nat)+↑(3:Nat)=j+77 by omega] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases v : i<j+74
  · have q : run x 4 i=run (Steer.wall 0) 4 i := by
      apply light_cone
      intro y _ e
      rw [h.before _ (by omega),Steer.wall,Int.sub_zero]
    have := h.phase
    rw [q,Steer.run_wall,Steer.wall,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  let n := (i-(j+74)).toNat
  have q : j+70+↑(4:Nat)+↑n=i ∧ n<3 := by unfold n;omega
  have e := lo n q.2
  rw [q.1,show (1:Nat).testBit n=Steer.base (↑n-3) from
    (by decide +kernel : ∀v : Fin 3,(1:Nat).testBit v.val=Steer.base (↑v.val-3)) ⟨n,q.2⟩] at e
  rw [←e,Steer.wall]
  congr 1;omega

def skips : List Slot → Nat
  | [] => 0
  | k::s => if armed k then 0 else skips s+1

theorem skipped (s : List Slot) : skips s≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons k s ih => rw [skips,List.length_cons];split <;> omega

theorem At.first (h : At x j s) (a : signal s=true) :
    Steer.Present (run x 4) (j+548*↑(skips s)+77) false ∧
    ∀i<j+548*↑(skips s)+78,x i=Steer.base i := by
  induction s generalizing j with
  | nil => contradiction
  | cons k s ih =>
    cases k with
    | off =>
      have q := ih h.skip (by simpa [signal,armed] using a)
      rw [skips,if_neg (by decide),show j+548*↑(skips s+1:Nat)=j+548+548*↑(skips s) by omega]
      exact q
    | call | retry =>
      rw [skips,if_pos (by decide),Int.natCast_zero,Int.mul_zero,Int.add_zero]
      exact ⟨h.turn rfl,h.before⟩

theorem At.silent (h : At x j s) (a : signal s=false) (t : Nat) :
    run x t 0=run (Steer.wall 0) t 0 := by
  induction s generalizing j with
  | nil =>
    have := h.phase
    have := h.far
    have w := h.guard.repeat (t/11)
    change Steer.Present (run x (11*(t/11))) (j+525+1*↑(t/11:Nat)) true at w
    rw [show t=11*(t/11)+t%11 by omega,run_add,w.shield _ _ (by omega),Steer.run_wall]
    unfold Steer.wall Steer.base
    congr 2;omega
  | cons k s ih =>
    cases k with
    | off => exact ih h.skip (by simpa [signal,armed] using a)
    | call | retry => contradiction

def pin (s : List Slot) := 101+548*skips s
def deadline (s : List Slot) := 52+65*((pin s-4)/19)

theorem report (h : At x 23 s) (a : signal s=true) :
    ∃t,matchAt x t ∧ t+11≤deadline s := by
  obtain ⟨t,u,q⟩ := arrives (h.first a).1 (by omega)
  exact ⟨4+t,(Steer.Motor.Signal.delay _ _).mpr q,by unfold deadline pin;omega⟩

theorem earliest (h : At x 23 s) (a : signal s=true) (t : Nat) (e : matchAt x t) :
    pin s≤t+11 := by
  apply Classical.byContradiction
  intro l
  have v (u : Nat) (b : u≤t+11) : run x u 0=run (Steer.wall 0) u 0 := by
    apply light_cone
    intro i _ w
    rw [(h.first a).2 _ (by unfold pin at l;omega),Steer.wall,Int.sub_zero]
  apply plateQuiet 0 t
  unfold matchAt at *
  rwa [v t (by omega),v (t+1) (by omega),v (t+11) (by omega)] at e

theorem alarm (h : At x 23 s) : heard x ↔ signal s=true := by
  cases a : signal s
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,e⟩
    apply plateQuiet 0 t
    unfold matchAt at *
    simpa only [h.silent a] using e
  obtain ⟨t,e,_⟩ := report h a
  exact iff_of_true ⟨t,e⟩ rfl

variable (m : Nat) (h : fits s m) (l : legal s)
include h l

theorem physical : heard (install s m) ↔ ∃i,Triple (Latch.initial U (input s m)) i :=
  (alarm (setup m h)).trans (source s m h l).explicit.symm

theorem agreement : heard (install s m) ↔
    ∃i,(mount s m).bit i=true ∧ (mount s m).bit (i+10)=true ∧ (mount s m).bit (i+20)=true :=
  (alarm (setup m h)).trans ((mount s m).answer (source s m h l)).symm

end Rule30.TrackChime.Rally

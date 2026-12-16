import Rule30.CouplerCurrentEar

/-! A single-column receiver placed a few sites beyond the
eastward crossing of a tap. The first change of the clock on
a failed attempt occurs at the incompatible phase. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open QueueVeto.FuseLine (relay)

def hops (d : Nat) :=
  let k := (d+41)/39
  if (39*k-d)%11=2 then k+1 else k

theorem geometry (d : Nat) (e : 200≤d) :
    0<hops d ∧ d+3≤39*hops d ∧ 39*hops d≤d+80 ∧
    (d-13*hops d+7*hops d)%11≠9 ∧ d/4+11≤d-13*hops d := by
  unfold hops
  dsimp only
  split <;> omega

def Range (x y : Row) (s : Int) (d : Nat) :=
  ∀i,s-↑d≤i → x i=y i

variable {x y : Row} {s : Int} {d a : Nat}

theorem carried (h : live y s) (g : Range x y s (d+80)) (l : 200≤d)
    (r : a≤d/4) :
    Hear (run x a) (s-13*↑(hops d)) ∧
    First x (s-13*↑(hops d)) (26*hops d) := by
  obtain ⟨b,c,e,_,f⟩ := geometry _ l
  let k := s-13*↑(hops d)
  have z (t : Nat) (m : t≤26*hops d) : run x t k=run y t k :=
    light_cone (fun i p _ => g i (by unfold k at p;omega))
  have u (t : Nat) (m : t≤26*hops d) : pulse x k t ↔ pulse y k t := by
    rw [pulse,pulse,z _ (by omega),z _ (by omega),z _ m]
  have q := relay h b
  have v := (u _ (Nat.le_refl _)).mpr q.1
  refine ⟨?_,v,fun t p w => q.2 _ p ((u _ (by omega)).mp w)⟩
  apply matchEar (m:=hops d) (t:=26*hops d-2) (by omega) _ _ (by omega)
  · rw [Nat.sub_add_cancel (by omega)]
    exact v
  intro t p
  exact (z _ (by omega)).trans (clear h (by omega))

theorem stopped (h : live y s) (g : Rightmost x y (s-↑d)) (l : 200≤d)
    (r : a≤d/4) :
    ¬Hear (run x a) (s-13*↑(hops d)) := by
  obtain ⟨_,c,_,e,f⟩ := geometry _ l
  let t := d-13*hops d
  have q : t+2<26*hops d := by unfold t;omega
  apply muteEar (t:=t) (m:=hops d) (by unfold t;omega) _ _ e
  · rw [←clear h q,show s-13*↑(hops d)=s-↑d+↑t by unfold t;omega]
    exact (g.after t).1
  intro u p
  rw [←clear h (by omega : u+2<26*hops d)]
  exact (g.after u).2 _ (by unfold t at p;omega)

end Rule30.Coupler.Current

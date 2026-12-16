import Rule30.CopperGuardConeTrack

/-!
Allow an influence seeded anywhere at or to the east of any
current data tap, including the last one. Its delivery within
twice the current dyadic unit still bounds the source computation.
The input-dependent allowance L is additional physical time.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false


variable {c : Clock} {a i : Int} {d j r n t extra : Nat} {p : Program} {w v : Word}

theorem West.anyBit (h : West c.x a d) (e : c.E+n=age j v)
    (l : r≤j+v.length) (g : Influence c i r n t) :
    3*(c.P*2^j)≤budget c a d i+t := by
  have k := Queue.Binary.Drift.envelope h.drift e r l
  obtain ⟨y,m,u,q,z⟩ := g
  have b : spot c r n≤m+↑t :=
    Int.le_of_not_gt (fun f => z (light_cone fun k _ x => q k (by omega)))
  unfold budget room spot Queue.Binary.Drift.position at *
  omega

def Data (c : Clock) (p : Program) (w : Word) (i : Int) (lead extra : Nat) :=
  ∃ j r t, live p w j ∧ r≤j+(state p w j).tape.length ∧ CTS.halted (state p w (j+lead)) ∧
    t≤2*(c.P*2^j)+extra ∧ Influence c i r (elapsed p w j) t

theorem West.data (h : West c.x a d) (e : c.E=age 0 w) {lead : Nat}
    (g : Halts CTS.next CTS.halted (CTS.initial p w) → Data c p w i lead extra) :
    stop p w ((budget c a d i+extra).log2+lead)=true ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [stop,decide_eq_true_eq]
  constructor
  · exact fun z => ⟨_,z⟩
  intro s
  obtain ⟨j,r,t,m,l,z,u,q⟩ := g s
  have b := h.anyBit (Queue.Binary.reaches e m).2.1 l q
  have scale := Nat.le_mul_of_pos_left (2^j) c.positive
  have r : j≤(budget c a d i+extra).log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos j;omega)).mpr (by omega)
  exact DoubleRelay.Bobbin.Track.halt_later (x:=CTS.initial p w) z (by omega)

end Rule30.Copper.GuardCone

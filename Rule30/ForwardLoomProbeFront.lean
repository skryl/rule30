import Rule30.ForwardLoomProbeProfile

/-! The first differing symbol on the right-moving ray produces
an actual one-site discrepancy at its western edge. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Motion.Vault.Ray (readout read)
open Seam (LeftOf)

theorem physical (p : Rail) (x t : Nat) :
    let z := run (build p x) t
    (z (1+t),z (1+t) || z (2+t))=readout x t := read _ _ _

variable {x y r : Nat}

theorem common_until (h : ∀k<r,readout x k=readout y k) (p : Rail) (u : Nat) (l : u≤r) :
    LeftOf (run (build p x) u) (run (build p y) u) u := by
  induction u with
  | zero =>
    intro i e
    rw [run,run,build,build,if_pos (by omega),if_pos (by omega)]
  | succ u ih =>
    have e := ih (by omega)
    have k := physical p x u
    rw [h u (by omega),←physical p y u] at k
    obtain ⟨a,b⟩ := Prod.mk.inj k
    intro i w
    rw [run,run,step,step,e _ (by omega)]
    by_cases t : i=1+↑u
    · rw [t,localRule,localRule,show (1:Int)+↑u+1=2+↑u by omega,b]
    rw [e _ (by omega)]
    by_cases v : i+1=1+↑u
    · rw [v,a]
    rw [e _ (by omega)]

def Fork (X Y : Row) (r : Nat) :=
  LeftOf X Y r ∧ X (1+r)≠Y (1+r)

variable (h : Split x y r)
include h

theorem Split.common (p : Rail) (u : Nat) (l : u≤r) :
    LeftOf (run (build p x) u) (run (build p y) u) u :=
  common_until h.1 p u l

theorem Split.fork (p : Rail) :
    let s := start r (extra x y r)
    Fork (run (build p x) s) (run (build p y) s) r := by
  have u := h.common p r (Nat.le_refl _)
  have e := h.2
  have k := physical p x r
  have l := physical p y r
  dsimp only at k l
  dsimp only
  rw [extra,←k,←l,start]
  rw [←k,←l] at e
  simp only [Ne,Prod.mk.injEq] at e
  cases a : decide (run (build p x) r (1+↑r)=run (build p y) r (1+↑r)) with
  | true =>
    rw [Bool.toNat_true,run,run]
    have t := of_decide_eq_true a
    constructor
    · intro i v
      rw [step,step,u _ (by omega),u _ v]
      by_cases b : i+1=1+↑r
      · rw [b,t]
      rw [u _ (by omega)]
    rw [step,step,u _ (by omega),show (1:Int)+↑r+1=2+↑r by omega]
    simp only [Ne,localRule,Bool.xor_right_inj]
    exact fun j => e ⟨t,j⟩
  | false =>
    exact ⟨u,of_decide_eq_false a⟩

end Rule30.ForwardLoom.Probe

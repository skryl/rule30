import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagProbe

/-! The most distant defect from spatial periodicity measures the gap. The bound is on how far back we undo, independent of the absolute date. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

variable {M : Machine} {x : Row} {G L w j N : Nat} {a : Nat → Int}

def edge (a : Nat → Int) (f : Tape) (w j : Nat) :=
  bit a f (j+w) != bit a f j

def gap (a : Nat → Int) (f : Tape) (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if edge a f w (k+1) then k+1 else gap a f w k

theorem enough {f g : Tape} (a : Nat → Int) (e : ∀t≤N+w,f t=g t) :
    gap a f w N=gap a g w N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have u := bounded (f:=f) (g:=g) (j:=n+1) a (fun t l => e t (by omega))
    rw [gap,gap,edge,edge,u,bounded a e,ih fun t l => e t (by omega)]

theorem last {f : Tape} (u : edge a f w j=true)
    (v : ∀s>j,edge a f w s=false) (l : j≤N) : gap a f w N=j := by
  induction N with
  | zero => rw [gap];omega
  | succ n ih =>
    rw [gap]
    by_cases q : j=n+1
    · rw [q] at u ⊢;simp [u]
    rw [v _ (by omega)]
    exact ih (by omega)

theorem measured (h : Room M G) (f : Active x M G 0)
    (p : Walk a) (b : a 0=408) (l : L≤N) :
    gap a (viewAt x (fun t => a t+L)) (length G M.d) N=L := by
  apply last _ _ l
  · rw [edge,reaches p,reaches p,b,
      show (408:Int)+↑L-↑(L+length G M.d:Nat)=(408:Int)-↑(Balanced.period G M.d)
        by rw [width];unfold length;omega,
      show (408:Int)+↑L-↑L=408 by omega,prior h f,low h f]
    rfl
  intro z v
  rw [edge,reaches p,reaches p,b,
    show (408:Int)+↑L-↑(z+length G M.d:Nat)=(408:Int)+↑L-↑z-↑(Balanced.period G M.d)
      by rw [width];unfold length;omega,west h f _ (by omega)]
  simp

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

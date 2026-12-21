import Rule30.LampStopCarrier29RimWave

/-! A local comparison made only at fixed sites. Any eventual agreement there would force agreement everywhere to the west. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def Match (x : Row) (lag : Nat) (gap z : Int) (t : Nat) :=
  run x (t+lag) z=run x t (z-gap)
def Change (x : Row) (lag : Nat) (gap z : Int) (t : Nat) :=
  ¬(Match x lag gap z t ∧ Match x lag gap (z+1) t)

def Fires (x : Row) (lag : Nat) (gap z : Int) :=
  ∀r : Nat,∃t≥r, Change x lag gap z t

variable {x : Row} {n p t k lag r : Nat} {b : Bool} {gap z : Int}

theorem westOf (h : ∀u≥r,Match x lag gap z u ∧ Match x lag gap (z+1) u)
    {j : Int} (l : j≤z+1) (u : Nat) (a : r≤u) : Match x lag gap j u := by
  have f (d : Nat) : ∀u≥r,Match x lag gap (z-↑d) u ∧ Match x lag gap (z-↑d+1) u := by
    induction d with
    | zero => simpa
    | succ d ih =>
      intro v q
      rw [show z-↑(d+1:Nat)=z-↑d-1 by omega,show z-↑d-1+1=z-↑d by omega]
      refine ⟨?_,(ih v q).1⟩
      have g := (ih (v+1) (by omega)).1
      obtain ⟨c,e⟩ := ih v q
      unfold Match at g c e ⊢
      rw [show v+1+lag=v+lag+1 by omega,run,run,Rule30.step,Rule30.step,localRule,localRule,
        c,e,show z-↑d-gap+1=z-↑d+1-gap by omega,Bool.xor_left_inj,
        show z-↑d-gap-1=z-↑d-1-gap by omega] at g
      exact g
  rw [show j=z-↑(z+1-j).toNat+1 by omega]
  exact (f _ u a).2

theorem changeAt (g : ArrivalAt x n p t b) (v : lag≤t) (a : r≤t-lag)
    (l : 2-↑n+↑t≤z+1) (h : trit x (n-(lag-gap.toNat)) (t-lag)=mode (p+t))
    (f : 0≤gap) (d : gap.toNat≤lag) (u : lag-gap.toNat≤n) :
    ∃s≥r, Change x lag gap z s := by
  by_cases e : ∀s≥r,Match x lag gap z s ∧ Match x lag gap (z+1) s
  · have i := westOf e (j:=2-↑n+↑t) l _ a
    have j := westOf e (j:=1-↑n+↑t) (by omega) _ a
    unfold Match at i j
    rw [Nat.sub_add_cancel v] at i j
    have m := g.raw.2
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame,i,j,←h,Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame,
        show (2-↑(n-(lag-gap.toNat):Nat)+↑(t-lag:Nat):Int)=2-↑n+↑t-gap by omega,
        show (1-↑(n-(lag-gap.toNat):Nat)+↑(t-lag:Nat):Int)=1-↑n+↑t-gap by omega] at m
    exact False.elim (m rfl)
  by_cases q : ∃s≥r, Change x lag gap z s
  · exact q
  exact False.elim (e (fun s u => Classical.byContradiction (fun w => q ⟨s,u,w⟩)))

theorem Wave.shortFires (h : Wave x n p t b) (z : Int) : Fires x 58 58 z := by
  intro r
  let k := t+r+(-z).toNat+1
  have g := h k
  have l : 58≤t+223*k := by unfold k;omega
  apply changeAt g l (by unfold k;omega) (by unfold k;omega) _ (by decide) (by decide) (by omega)
  rw [show n+293*k-(58-(58:Int).toNat)=n+293*k by omega]
  exact (g.prior _ (by omega)).trans (mode_congr (by omega))

theorem Wave.verticalFires (h : Wave x n p t b) (z : Int) : Fires x 16994 0 z := by
  intro r
  let k := t+r+(-z).toNat+100
  have g := h (k+58)
  have l : 16994≤t+223*(k+58) := by unfold k;omega
  apply changeAt g l (by unfold k;omega) (by unfold k;omega) _ (by decide) (by decide) (by omega)
  rw [show n+293*(k+58)-(16994-(0:Int).toNat)=n+293*k by omega]
  exact ((h k).prior _ (by omega)).trans (mode_congr (by omega))

theorem Stock.same {y : Row} {q : Nat} (s : Stock x n p) (u : Stock y n q)
    (e : p%58=q%58) (i : Int) (l : i≤ -↑n) : x i=y i := by
  let j := (-i-↑n).toNat
  rw [show i= -↑(n+293*(j/293)+j%293:Nat) by unfold j;omega,
      s (j/293) _ (by change j%293<293;omega),u (j/293) _ (by change j%293<293;omega),
      Plate.word,Plate.word,show (p+9*(j/293))%58=(q+9*(j/293))%58 by omega]

theorem Stock.still (s : Stock x n p) (e : ∀i<t+lag,trit x n i=mode (p+i))
    (l : z+1≤ -↑n) (c : lag%58=0)
    (d : gap=(lag:Int) ∨ (gap=0 ∧ lag=16994)) : ¬Change x lag gap z t := by
  have g := s.until e
  have f := s.until (t:=t) (fun i h => e i (by omega))
  have h (j : Int) (a : j≤ -↑n) : Match x lag gap j t := by
    have w := g.same f (by omega) (j-↑(t+lag:Nat)) (by omega)
    rw [Ruler.frame,show j-↑(t+lag:Nat)+↑(t+lag:Nat)=j by omega] at w
    unfold Match
    rw [w]
    rcases d with d|⟨rfl,rfl⟩
    · rw [Ruler.frame,d,show j-↑(t+lag:Nat)+↑t=j-↑lag by omega]
    rw [show j-↑(t+16994:Nat)=j-↑t-16994 by omega,f.period _ (by omega),
      Ruler.frame,show j-↑t+↑t=j by omega,Int.sub_zero]
  exact fun m => m ⟨h z (by omega),h (z+1) l⟩

end Rule30.LampStop.Carrier29.Rim

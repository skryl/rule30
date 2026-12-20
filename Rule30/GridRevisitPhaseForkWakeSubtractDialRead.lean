import Rule30.GridRevisitPhaseForkWakeSubtractDial

/-!
One request pin selects an unbounded wait. Every bit of that wait
affects a specified raw register output on each of three successive
staggered stages. The stage positions relative to the launch depend
only on the finite panel and bit index. Decoding is a separate
external description of the information present in those cells.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Dial
open Arithmetic (Tape)
open TrackSpool.Quotient.Delay
open Trail (Panel)
open HiddenTile.Relay (put)
open Ruler (frame)
open Loop (port)
set_option maxHeartbeats 2500000

def fit (p : Panel) (x : Row) : Row := fun i =>
  if i<port then p.initial (port-1-i).toNat else x i
def load (p : Panel) (k : Nat) (c : Bool) := fit p (Loop.program k c 0)
def idle (p : Panel) (c : Bool) := fit p (Loop.dormant c 0)
def row (p : Panel) (k : Nat) (c : Bool) := frame (load p k c) (date k)
def bus (p : Panel) (k : Nat) (c : Bool) (n : Nat) := Lane.lane (row p k c) port n
def output (p : Panel) (k : Nat) (c : Bool) (n i : Nat) := bus p k c n (tap p i)

variable (p : Panel) (k : Nat) (c : Bool)

theorem ready : Ready (load p k c) p k c := by
  constructor
  · refine (Loop.incoming k c 0).congr ?_
    intro i h
    rw [load,fit,if_neg (by omega)]
  funext i
  rw [Time.west,load,fit,if_pos (by omega),show (port-1-(port-1-↑i)).toNat=i by omega]

theorem pin :
    idle p c (query 0 (4*k))=true ∧ put (idle p c) (query 0 (4*k)) false=load p k c := by
  have h : port≤query 0 (4*k) := by unfold query home port;omega
  obtain ⟨g,z⟩ := Loop.pin k c 0
  constructor
  · rw [idle,fit,if_neg (by omega),g]
  rw [load,←z,idle]
  funext i
  by_cases l : i<port
  · rw [put,if_neg (by omega),fit,fit,if_pos l,if_pos l]
  simp only [put,fit,if_neg l]

theorem fixed (i : Int) (h : i<port-1-↑p.width ∨ home 0 1≤i) :
    idle p c i=if i<port then false else (record false).testBit ((i-3159).toNat%12226) := by
  rcases h with h|h
  · rw [idle,fit,if_pos (by omega),if_pos (by omega)]
    exact (front p 0).2 _ (by omega)
  have a : port≤i := by unfold port;unfold home at h;omega
  rw [idle,fit,if_neg (by omega),if_neg (by omega),Loop.background _ _ i (Or.inr h),
      if_neg (by unfold Subtract.ray;unfold port at a;omega)]

theorem command : row p k c port=false ∧ row p k c (port+1)=c := by
  have z := (ready p k c).reached.2
  have r := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  exact ⟨r.trans (by cases c<;>decide +kernel),(z 1 (by decide)).trans (by cases c<;>decide +kernel)⟩

theorem sample {n : Nat} (l : n≤3) (i : Nat) :
    output p k c n i=(counter p).sample (process p c n) k i := by
  change Lane.lane (frame (load p k c) (date k)) port n (tap p i)=_
  rw [(ready p k c).passed l]
  rfl

theorem switch {n : Nat} (l : n≤3) (i : Nat) :
    output p (k+2^i) c n i=(!output p k c n i) ∧
    ∀r,r<tap p i → bus p (k+2^i) c n r=bus p k c n r := by
  constructor
  · rw [sample _ _ _ l,sample _ _ _ l,(counter p).flip (lawful p c n)]
  intro r h
  unfold bus row
  rw [(ready p _ c).passed l,(ready p k c).passed l]
  exact (counter p).same (lawful p c n) k i r h

theorem information {n : Nat} (l : n≤3) (m : Nat) :
    (counter p).decode (process p c n) (bus p k c n) m=k%2^m :=
  (counter p).read (lawful p c n) _ m k (fun i _ => sample p k c l i)

theorem cell (n i : Nat) :
    let r := tap p i
    run (load p k c) (date k+Lane.tick n r) (Lane.site port n r+↑(date k))=output p k c n i := by
  unfold output bus row Lane.lane
  rw [later]

theorem causal (n i m : Nat) :
    let r := tap p i
    let y := run (row p k c) (Lane.tick n r)
    let j := Lane.site port n r
    y j=output p k c n i ∧
    run (put y j (!y j)) m (Lane.site port (n+m) r)=(!output p k c (n+m) i) :=
  ⟨rfl,Lane.downstream _ _ _ _ _⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Dial

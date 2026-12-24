import Rule30.CouplerStripeSelectBankVotePivotAddress
import Rule30.CouplerStripeSelectBankVotePivotTiming

/-! A single physical bit drives the next wait,
the following address decision, and the subsequent data read.
A finite western suffix is enough for all outgoing chains. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Update (x : Row) (n : Nat) (v : Bool) : Prop where
  first : Gate (right x (turn n)) true (!v)
  second : Gate (right x (ask n)) false (!v)
  route : History x n v
  live : Flow.Link x (turn n) 6 true false
  firstWait : Flow.pause x 31 (Depth.slot 6) (turn n+9) 0=1
  timing : Fork.nextWait x (turn n) 6 false=0 ↔ v=false
  chooses : Depth.Scan (right x (ask n)) true 7 true ↔ Fork.nextWait x (turn n) 6 false=0

variable {x : Row} {c : Bool}

theorem update (h : State x false c) (e : Edge x) (n : Nat) :
    Update x n (Depth.bit c n) := by
  have r := history h n
  have z := link h e (east (atTurn h n)) (by decide) r.scan
  obtain ⟨w,v⟩ := timing (atTurn h n) z
  have m : Fork.nextWait x (turn n) 6 false=0 ↔ Depth.bit c n=false := by simpa using v
  refine ⟨gate (atTurn h n),gate (atAsk h n),r,z,w,m,?_⟩
  rw [near h,r.written,m]

structure Enabled (x : Row) : Prop where
  state : State x false false
  adj : x (-14)=false
  edge : Edge x

theorem original : Enabled (Depth.base true) :=
  ⟨plain,Depth.origin _ _ (by decide),0,Flow.startEdge true⟩

theorem loaded {k : Nat} (l : 8≤k) (v : Bool) : Enabled (Depth.load true k v) := by
  have h := Depth.preserved true k v
  have f : Shared (-14) (Depth.load true k v) (Depth.base true) :=
    fun i e => h i (by unfold Depth.slot;omega)
  have p : Flow.Patch (Depth.load true k v) (Depth.base true) (Depth.slot k) 1 := by
    intro i u
    rw [Depth.load,if_neg (by unfold Flow.site at u;omega)]
  have z (i : Int) (u : -14≤i) (w : i<0) := (f i u).trans (Depth.origin _ _ w)
  exact ⟨⟨fun i u => f _ (by omega),z _ (by decide) (by decide),z _ (by decide) (by decide)⟩,
    z _ (by decide) (by decide),Flow.patchEdge (Flow.negative k) p⟩

structure Pair (x : Row) (j : Nat) : Prop where
  first : Update x (2*j) false
  near : Flow.Link x (ask (2*j)) 7 true true
  second : Update x (2*j+1) true
  far : ∃k a,8≤k ∧ Flow.Link x (ask (2*j+1)) k true a

theorem alternate (h : Enabled x) (j : Nat) : Pair x j := by
  have r := h.state
  have z := update r h.edge (2*j)
  have w := update r h.edge (2*j+1)
  rw [Depth.bit,Depth.odd,decide_eq_false (by omega)] at z
  rw [Depth.bit,Depth.odd,decide_eq_true (by omega)] at w
  refine ⟨z,link r h.edge (east (atAsk r _)) (by decide) (even r j),w,?_⟩
  have i := (r.fixed 0 (by decide)).trans (Flow.startEdge true).1
  obtain ⟨k,a,l,g⟩ := deep h.edge i (by unfold ask;omega) (odd r h.adj j)
  exact ⟨k,a,l,link r h.edge (east (atAsk r _)) (by omega)
    (Triple.depth (ready (atAsk r _)) g)⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot

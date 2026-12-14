import Rule30.WatchHeadScaleLaunch

/-!
The whole gap and the opposing packet agree for all assignments
to the two just-written parities. The mask below them is one.
-/
namespace Rule30.HeadScale
open Preload (Before pre restore)
open HeadRates (Bits)
open HeadCascade (block nor Meter)
open HeadCompare (replace)

private theorem mask (f : Preload.Bits) (x : Bool) : pre 1 f=pre (1+2*x.toNat) f := by
  have h (i : Nat) : restore 1 f (i+1)=restore (1+2*x.toNat) f (i+1) ∧
      restore 1 f (i+2)=restore (1+2*x.toNat) f (i+2) := by
    induction i with
    | zero => cases x <;> exact ⟨rfl,rfl⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [restore,ih.2,ih.1]
      rfl
  funext i
  exact (h i).2

structure Channel (v : Row) (c : Input) (x : Bool) : Prop where
  packet : Packet.Has v (c.marker-17) 18 (block true c.k)
  gap : ∀ j, c.marker<j → j<c.source → v j=false
  source : v c.source=x
  beacon : ∃ i : Nat, i≤10 ∧ v (c.source+↑i)=true

variable {v : Row} {c : Input} {b : Bits} {q : Bool}

theorem prepare (h : Mouth v c.source b)
    (g : Before v (c.source-1) c.width (pre 1 c.target)) :
    Channel (step v) c (nor b.x b.y) := by
  have a : Packet.Has v (c.source-1) 2 (1+2*(v c.source).toNat) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with e|e
    · rw [e,Int.natCast_zero,Int.add_zero,h.guard]
      cases v c.source <;> rfl
    rw [e,show c.source-1+↑(1:Nat)=c.source by omega]
    cases v c.source <;> rfl
  rw [mask c.target (v c.source)] at g
  have l := g.next a
  rw [Int.sub_add_cancel] at l
  have z := c.geometry
  have ready (j : Int) (lo : c.marker-17≤j) (hi : j<c.source) :
      step v j=(block true c.k).testBit (j-(c.marker-17)).toNat := by
    have r := l (c.source-1-j).toNat (by omega)
    rw [Input.target,show c.source-1-↑(c.source-1-j).toNat=j by omega] at r
    exact r
  refine ⟨?_,?_,h.send,h.beacon⟩
  · intro i hi
    rw [ready _ (by omega) (by omega),show
      (c.marker-17+↑i-(c.marker-17)).toNat=i by omega]
  intro j lo hi
  rw [ready _ (by omega) hi,HeadCascade.short _ _ (by omega)]

theorem Input.launch (c : Input) : Channel (run c.seed 1473) c c.near := by
  have u := prepare c.mouth c.prepared
  rw [c.two] at u
  simpa [nor,show run c.seed 1473=step (run c.seed 1472) from rfl] using u

theorem Input.changed (c : Input) (x y : Bool) :
    Channel (step (replace (run c.seed 1472) (c.source-1) x y)) c (nor x y) := by
  apply prepare (c.mouth.edit x y)
  intro i hi
  rw [replace,if_neg (by omega),if_neg (by omega),c.prepared i hi]

theorem Channel.ordered (h : Channel v c q) (o : c.low≤c.high) :
    Meter v 0 c.high c.low c.k := ⟨o,h.packet,h.gap⟩

end Rule30.HeadScale

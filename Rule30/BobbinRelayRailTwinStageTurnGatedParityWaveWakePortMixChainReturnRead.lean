import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnFamily

/-!
Absolute launch tails and the two permanent readouts in original coordinates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Fixed (y : Row) (t : Nat) :=
  (∀q≥48*t,y (-908-↑q)=band 0 (q+23)) ∧
  (∃k : Nat,∀a : Int,↑k<a → y a=false)

variable {x y : Row} {o z : Int} {T n N r u U t : Nat} {b : Bool}

theorem fixed (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (q : Landing x o T n U)
    {a a' : Tape} (w : report x o T n N r u a=true) (e : report x o T n N r u a'=false)
    (c : Bool) (f : Plan) (m : Nat) (j v : Bool) :
    Fixed (machine x o T n N r u U c a a' f m j v) (endAt (date N r+u) m U) := by
  have s := family h l g q w e c f m
  exact ⟨western (s.2 j v).1.1,_,(launch h l g r U c (if v then a' else a)
    (bias x o T n N r u a' ^^ j) f m).1⟩

/-- All dates and locations in the original moving frame. -/
theorem direct (h : Drifted x o T) (q : Landing x o T n U)
    (a : Stored y x (z+3) o t U T n b) (j : Nat) :
    let d := (↑(address x o T n) : Int)
    let p := period n
    let s := t+(p+p)*(j+1)
    rail y z s (d+3)=b ∧ rail y z (s+p) (d+3)=(!b) ∧
      rail y z (s+3) (d+6)=(!b) ∧ rail y z (s+p+3) (d+6)=b := by
  intro d p s
  have g := a.2.2.2.2 (j+1)
  rw [read,read,a.2.1 _ (Nat.le_refl _)] at g
  have e := replayed h q a j
  have l (s : Nat) (i : Int) : rail y z s (i+3)=rail y (z+3) s i := by
    rw [rail,rail,show z-↑s+(i+3)=z+3-↑s+i by omega]
  rw [show d+6=d+3+3 by omega,l s d,l (s+p) d,l (s+3) (d+3),l (s+p+3) (d+3)]
  exact ⟨g.1,g.2,e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return

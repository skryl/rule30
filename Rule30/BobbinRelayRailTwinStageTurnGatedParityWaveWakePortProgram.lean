import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortOperate

/-!
A single starting phase supports nonlinear faces for any pair of loaded lower coordinates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write.Face

/-- A single fixed word with two designated logical data inputs. -/
def pins (w : Tape) (i j : Nat) (a b : Bool) : Tape :=
  fun k => if k=i then a else if k=j then b else w k

def Program (x : Row) (o : Int) (T n N r i j : Nat) :=
  ∃w p q c,∀a b : Bool,
    control x o T n N r (pins w i j (a ^^ p) (b ^^ q))=(c ^^ (a && b))

variable {x : Row} {o : Int} {T n N r i j : Nat}

theorem literal {u w : Tape} {a b : Bool} (l : Panel u w n i j a b) :
    ∀k<n,u k=pins w i j a b k := by
  intro k v
  by_cases e : k=i
  · rw [pins,if_pos e,e,l.1]
  by_cases g : k=j
  · rw [pins,if_neg e,if_pos g,g,l.2.1]
  rw [pins,if_neg e,if_neg g,l.2.2 k v e g]

theorem program (h : Drifted x o T)
    (u : Surface (Write.Table x o T (warm x o T n N r))
      (Write.line x o T n (warm x o T n N r)) n i j) :
    Program x o T n N r i j := by
  obtain ⟨w,p,q,c,z⟩ := u
  refine ⟨w,p,q,c,?_⟩
  intro a b
  obtain ⟨k,l,v,y⟩ := z a b
  exact (encode h l (literal v)).trans y

theorem shared (h : Drifted x o T) (n N : Nat) :
    ∃r<4,∀i<n,∀j<n,i≠j → Program x o T n N r i j := by
  have l : since x o T (n+1)≤warm x o T n N 0 := by unfold warm;omega
  obtain ⟨r,g,e,_⟩ := Write.physical h l
  rw [show warm x o T n N 0+r=warm x o T n N r by unfold warm;omega] at e
  have y := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
  refine ⟨r,g,?_⟩
  intro i u j v a
  exact program h (Write.Face.restriction h (by unfold warm;omega) e u v a)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port

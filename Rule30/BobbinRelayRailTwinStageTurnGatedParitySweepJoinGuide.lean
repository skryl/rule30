import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinPilot

/-!
The heads remain strictly separated after the launch through the entire edge search. By the first alert the width ray is already locked.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Clear (x : Row) (t F : Nat) : Prop where
  earlier : ∀s,0<s → s≤t → (pilot x s).1<cursor x s
  later : ∀s,t≤s → (pilot x s).1=site s F

variable {x : Row} {F t s w i : Nat}

theorem rightward (x : Row) (s : Nat) : -951≤cursor x s := by
  induction s with
  | zero => exact Int.le_refl _
  | succ s ih =>
    change -951≤cursor x s+↑(Head.move (Rule30.run x s) (cursor x s))
    omega

theorem clearBlock (h : Base x) (l : i<5) (e : sight w<t)
    (d : ∀s≤t,(s : Int)-1015≤cursor (change x (ray w+i)) s) :
    Clear (change x (ray w+i)) t (ray w+i) := by
  constructor
  · intro s u v
    by_cases a : s≤sight w
    · rw [hunting h a]
      exact Int.lt_of_lt_of_le (by unfold shift;omega) (rightward _ _)
    rw [locked h l (by omega)]
    exact Int.lt_of_lt_of_le (by unfold site ray;omega) (d s v)
  exact fun s y => locked h l (by omega)

theorem clear (h : Base x) (k : 123≤F) (e : sight (block F)<t)
    (d : ∀s≤t,(s : Int)-1015≤cursor (change x F) s) :
    Clear (change x F) t F := by
  let i := (F-123)%5
  have a : ray (block F)+i=F := by unfold i ray block;omega
  have b := clearBlock (w:=block F) (i:=i) h (by unfold i;omega) e
  rw [a] at b
  exact b d

theorem separated {N i j : Nat} (u : i≤N) (v : j≤N) (c : Bool)
    (l : 123≤F) (a : sight (block F)<endAt (pulses N i j)) :
    Clear (change (initial N i j c) F) (endAt (pulses N i j)) F := by
  apply clear (base u v c) l a
  intro s d
  have q : Copies (change (initial N i j c) F)
      (Recovery.initial N i j c) (endAt (pulses N i j)) := by
    intro r b k z
    have h := Bank.close u v c b
    exact (inner (initial N i j c) F r
        (cursor (Recovery.initial N i j c) r+↑k) (by unfold site;omega)).trans
      (copies u v c r b k z)
  rw [Bank.same q d]
  exact Bank.close u v c d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join

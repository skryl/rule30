import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateGuide

/-!
A co-location check at one local transition is equivalent to selecting the active gate bank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The guide is optional for following the physical gates. An observer
wanting a separate assertion that the selected field is the programmable
field can check coincidence once, on the first tick at the new ray. -/
def Admit (x : Row) (t q : Nat) :=
  (reader x (date t (block q)+1)).1=(pilot x (date t (block q)+1)).1

theorem location {x y : Row} {F s : Nat} (h : Through x (change y F) F)
    (b : Base y) (l : 123≤F) (e : sight (block F)<s) :
    (pilot x s).1=site s F := by
  let i := (F-123)%5
  have a : ray (block F)+i=F := by unfold i block ray;omega
  have v : i<5 := by unfold i;omega
  have k : Through x (change y (ray (block F)+i)) (ray (block F)+i) := by rw [a];exact h
  rw [pilot,guideSame k b v s]
  exact (locked b v e).trans (by rw [a])

variable {n i j k q : Nat} {c : Bool} {d : Tape}

theorem meets (f : i<2^n) (g : j<2^n)
    (z : Selected (row n k i j c d) (endAt (charge n k i j)) q (j != 0) c) :
    Admit (row n k i j c d) (endAt (charge n k i j)) q ↔ q=mark n k := by
  have a := soon i j (Nat.le_succ (rank n k))
  have u : sight (block (mark n k))<endAt (charge n k i j) := a
  have l : 123≤mark n k := deep (by omega)
  have b : Base (launch (rank n k+1) i j c) :=
    base (ample f k).2 (ample g k).1 c
  have h : Through (row n k i j c d)
      (change (launch (rank n k+1) i j c) (mark n k)) (mark n k) := linked f g k c d
  rw [Admit,z.2.2.2,location h b l (by unfold date;omega)]
  unfold site
  omega

theorem conditional (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i)
    (k : Nat) (c : Bool) :
    let p := j != 0
    let t := endAt (charge n k i j)
    let y := reference n k i j c
    ∃q,∀m : Menu,
      let x := row n k i j c (words m)
      Selected x t q p c ∧
      (Admit x t q ↔ i-Rear.cost j=0) ∧
      (Admit x t q → ∀s<k,Carries x t q p s (m p s)) ∧
      (¬Admit x t q → ∀s<k,Same x y t q p s) := by
  obtain ⟨q,l,_,u⟩ := machine f g h k c
  refine ⟨q,?_⟩
  intro m
  obtain ⟨a,b,v⟩ := u m
  have e := (meets f g a).trans l
  exact ⟨a,e,fun z => b (e.mp z),fun z => v (fun t => z (e.mpr t))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate

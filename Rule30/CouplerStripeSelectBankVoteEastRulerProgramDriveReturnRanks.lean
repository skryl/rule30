import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnCross

/-! A record's raw branch output is the first value of a
chain with an unbounded Ruler field. At each rank its later
value and the decision of the next physical transfer both
toggle on adding the corresponding power of two to the epoch.
The marker dates are common to every record in the array. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared)
attribute [local irreducible] cell tile link header Switch.Register.right

def epoch (s m : Nat) := s*(m+1)-6+1

def digit (x : Row) (j : Nat) (i : Int) (s : Nat) (q : Nat → Bridge.Point) (m k : Nat) :=
  Flow.output x j i (epoch s m) (index i (q k))

def gate (x : Row) (j : Nat) (i : Int) (s : Nat) (q : Nat → Bridge.Point) (m k : Nat) :=
  decide (Flow.pause x j i (epoch s m) (index i (q k)+1)=0)

structure Change (x : Row) (j : Nat) (i : Int) (s : Nat) (q : Nat → Bridge.Point)
    (m k : Nat) : Prop where
  earlier : ∀n,n<index i (q k) →
    Flow.output x j i (epoch s (m+2^k)) n=Flow.output x j i (epoch s m) n
  dates : ∀n,n≤index i (q k)+1 →
    Flow.date x j i (epoch s (m+2^k)) n=(q k).tick+Flow.date x j i (epoch s m) n
  value : digit x j i s q (m+2^k) k=(!digit x j i s q m k)
  next : gate x j i s q (m+2^k) k=(!gate x j i s q m k)

variable {x : Row} {i : Int} {j t s : Nat} {b g : Bool} {op c : Bool}
  {rs ss : List Order} {r : Order} {q : Nat → Bridge.Point}

theorem changeAt (h : Seed x j) (l : 79≤i) (w : i+1<↑j)
    (a : Ranks x s q) (m k : Nat) : Change x j i s q m k := by
  have z := a.deep h k
  have p : Flow.site i (index i (q k))=Bridge.marker (q k) := by
    unfold Flow.site index
    omega
  have y : East.Visit x (q k).tick (q k).slot (q k).side := a.ready _
  have e : Shared (Bridge.marker (q k)+1) (right x (q k).tick) x := prefixCycle h y
  have f : right x (q k).tick (Bridge.marker (q k))=(!x (Bridge.marker (q k))) := by
    rw [East.blank h _ (by omega)]
    exact y.gap.mark
  rw [←p] at e f
  have d : epoch s (m+2^k)=(q k).tick+epoch s m := by
    have g := a.clock.1
    have v := a.clock.2.1
    have u : s≤s*(m+1) := Nat.le_mul_of_pos_right s (Nat.succ_pos m)
    rw [a.time,pulse,epoch,epoch,show m+2^k+1=2^k+(m+1) by omega,Nat.mul_add]
    omega
  constructor
  · intro n v
    rw [d,Ruler.output,Flow.equalOutput (i:=i) e _ _ _ (by unfold Flow.site;omega)]
  · intro n v
    rw [d,Ruler.date,Flow.equalDate (i:=i) e _ _ _ (by unfold Flow.site;omega)]
  · rw [digit,d,Ruler.output]
    exact Flow.flipOutput e f _ _
  rw [gate,gate,d,Ruler.pause]
  have u := Flow.opposite (beacon h) w e f (epoch s m)
  exact (show ∀r v : Nat,(r=0 ↔ v≠0) → decide (r=0)=(!decide (v=0)) by
    intro r v a;by_cases e : v=0 <;> simp [e] at a ⊢ <;> simp [a]) _ _ u

structure Lane (x : Row) (j : Nat) (i : Int) (s : Nat) (q : Nat → Bridge.Point)
    (b g : Bool) : Prop where
  starts : ∀m,Send x j i (epoch s m) b g
  reads : ∀m k,Reaches x j i (epoch s m) (q k) k
  flips : ∀m k,Change x j i s q m k
  data : Counter (digit x j i s q)
  control : Counter (gate x j i s q)

theorem lane (a : Ranks (board op c (rs++r::ss)) s q) :
    Lane (board op c (rs++r::ss)) (beaconAt (rs++r::ss))
      (source (rs++r::ss) rs.length) s q
      (branchBit r (select op c rs)) (sumBit r (select op c rs)) := by
  have h := (mounted op c (rs++r::ss)).seed
  have l := sourceLow rs ss r
  have w : source (rs++r::ss) rs.length+1<↑(high (size (rs++r::ss))) := by
    unfold source offset position high size
    omega
  have v (m : Nat) := releaseAt (atClock a.clock (m+1) (Nat.succ_pos _))
  have f := changeAt h l w a
  exact ⟨v,fun m => (v m).reaches h l a,f,counter (fun m k => (f m k).value),
    counter (fun m k => (f m k).next)⟩

theorem together (op c : Bool) (orders : List Order) :
    let x := board op c orders
    let j := beaconAt orders
    let s := 2^(j+14)
    ∃q,Ranks x s q ∧ ∀rs r ss,orders=rs++r::ss →
      Lane x j (source orders rs.length) s q
        (branchBit r (select op c rs)) (sumBit r (select op c rs)) := by
  have h := (mounted op c orders).seed
  obtain ⟨q,a⟩ := ranks h (East.scheduled h)
  refine ⟨q,a,?_⟩
  intro rs r ss e
  subst orders
  exact lane a

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return

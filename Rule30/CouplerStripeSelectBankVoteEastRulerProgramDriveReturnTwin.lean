import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPatch

/-! The neighbor west of a reference marker is a second
independent literal. It reverses the live operand and the
next result without altering the decision at the marker.
The comparison holds with either choice of marker edit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared)
attribute [local irreducible] cell Switch.Register.right

def second (x : Row) (q : Nat → Bridge.Point) (k : Nat) :=
  Flow.change x (Bridge.marker (q k)-1)

structure Twin (x y : Row) (j : Nat) (i : Int) (t n : Nat) : Prop where
  run : Chain y j i t
  dates : ∀l,l≤n+2 → Flow.date y j i t l=Flow.date x j i t l
  value : Flow.output y j i t n=Flow.output x j i t n
  keep : Flow.pause y j i t (n+1)=Flow.pause x j i t (n+1)
  operand : Flow.operand y j i t n=(!Flow.operand x j i t n)
  result : Flow.output y j i t (n+1)=(!Flow.output x j i t (n+1))
  decision : Flow.pause y j i t (n+2)=0 ↔ Flow.pause x j i t (n+2)≠0

variable {x y : Row} {i : Int} {j s : Nat} {b g : Bool} {q : Nat → Bridge.Point}

theorem twin (h : Flow.Beacon x j) (w : i+1<↑j) (t n : Nat)
    (z : ∀r,r≤Flow.site i (n+1) → x r=false) :
    Twin x (Flow.change x (Flow.site i (n+1))) j i t n := by
  let o := Flow.site i (n+1)
  have e : Flow.Edge (Flow.change x o) o := by
    constructor
    · rw [Flow.oppositeAt,z _ (Int.le_refl _)]
      rfl
    intro r u
    rw [Flow.change,if_neg (by omega),z r (Int.le_of_lt u)]
  have f := Flow.eastern x o
  have p := proceeds (Flow.inherits h f (by unfold o Flow.site;omega)) w e t
  have a := Flow.alternate h w t (n+1)
  have d := a.2.1 n (Nat.lt_succ_self _)
  refine ⟨p,a.1,d,Flow.equalPause f _ _ _ (Int.le_refl _),?_,a.2.2.1,a.2.2.2⟩
  have c := a.2.2.1
  rw [p.handoff n,Flow.cnot h w t n,d] at c
  exact (show ∀r v g : Bool,(r ^^ g)=(!(v ^^ g)) → r=(!v) by decide) _ _ _ c

theorem adjacent (h : Seed x j) (l : 79≤i) (w : i+1<↑j) (a : Ranks x s q)
    (v : Lane x j i s q b g) (k m : Nat) :
    let y := edit x q k
    let n := index i (q k)
    let t := epoch s m
    Twin x (second x q k) j i t n ∧ Twin y (second y q k) j i t n := by
  have p := (v.reads m k).site
  have d := a.deep h k
  have u : Flow.site i (index i (q k)+1)=Bridge.marker (q k)-1 := by
    rw [Flow.nextSite,p]
  have f : Shared (Bridge.marker (q k)+1) (edit x q k) x := Flow.eastern _ _
  have h' := Flow.inherits (beacon h) f (by omega)
  dsimp only [second]
  rw [←u]
  refine ⟨twin (beacon h) w _ _ (fun r e => East.blank h r (by omega)),twin h' w _ _ ?_⟩
  intro r e
  rw [edit,Flow.change,if_neg (by omega),East.blank h _ (by omega)]

theorem editedClock (h : Seed x j) (a : Ranks x s q) (k : Nat) :
    Clock (edit x q k) s := by
  have d := a.deep h k
  have f : Shared (Bridge.marker (q k)+1) (edit x q k) x := Flow.eastern _ _
  refine ⟨a.clock.1,a.clock.2.1,?_⟩
  intro r l
  rw [f.after s _ (by omega),f _ (by omega),a.clock.2.2 _ l]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return

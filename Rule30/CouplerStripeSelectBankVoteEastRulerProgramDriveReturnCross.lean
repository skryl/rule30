import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnMount

/-! At each record, the sum and the branch output physically
control the waiting time and CNOT of the next transfer. That
very chain subsequently crosses every Ruler marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right)
attribute [local irreducible] cell tile link header Switch.Register.right

def source (rs : List Order) (i : Nat) := position i-2+offset rs
def beaconAt (rs : List Order) := high (size rs)

structure Send (x : Row) (j : Nat) (i : Int) (t : Nat) (b g : Bool) : Prop where
  data : right x t i=b
  guard : right x t (i+1)=g
  first : Flow.output x j i t 0=b
  decision : Flow.pause x j i t 0=0 ↔ g=false
  result : Flow.output x j i t 1=(right x t (i-1) ^^ b)
  chain : Chain x j i t

variable {x : Row} {i : Int} {j t s : Nat} {b g : Bool} {op c : Bool}
  {rs ss : List Order} {r : Order} {q : Nat → Bridge.Point}

theorem transmit (h : Seed x j) (l : i+1<↑j) (u : right x t i=b)
    (v : right x t (i+1)=g) : Send x j i t b g := by
  have z := proceeds (beacon h) l (edge h) t
  have f : Flow.output x j i t 0=b := by
    rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero,u]
  refine ⟨u,v,f,?_,?_,z⟩
  · rw [Flow.immediate (z.issued 0).toFirst,Flow.date,Flow.site,
      Int.natCast_zero,Int.sub_zero,v]
  rw [z.handoff 0,f,Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]

def branchBit (r : Order) (a : Bool) := r.entry.u ^^ (r.entry.z || updateBit r.entry a)
def sumBit (r : Order) (a : Bool) := r.entry.z ^^ updateBit r.entry a

theorem releaseAt (h : Visit (unitRow op c (rs++r::ss)) t
    (position rs.length) (select op c rs) r) :
    Send (board op c (rs++r::ss)) (beaconAt (rs++r::ss))
      (source (rs++r::ss) rs.length) (t+1)
      (branchBit r (select op c rs)) (sumBit r (select op c rs)) := by
  apply transmit (mounted _ _ _).seed
  · unfold source position offset high size
    omega
  · rw [board,source,moved,←same,h.branch]
    rfl
  rw [board,source,show position rs.length-2+offset (rs++r::ss)+1=
    position rs.length-1+offset (rs++r::ss) by omega,moved,←same,h.sum]
  rfl

def index (i : Int) (q : Bridge.Point) := (i-Bridge.marker q).toNat

structure Reaches (x : Row) (j : Nat) (i : Int) (t : Nat) (q : Bridge.Point)
    (k : Nat) : Prop where
  site : Flow.site i (index i q)=Bridge.marker q
  distance : 94+k≤index i q
  later : t+94+k≤Flow.date x j i t (index i q)
  crossing : Flow.Transfer x (Bridge.marker q)
    (Flow.date x j i t (index i q)) (Flow.pause x j i t (index i q))
  handoff : Flow.output x j i t (index i q+1)=
    (Flow.operand x j i t (index i q) ^^ Flow.output x j i t (index i q))

theorem Send.reaches (v : Send x j i t b g) (h : Seed x j)
    (l : 79≤i) (a : Ranks x s q) (k : Nat) : Reaches x j i t (q k) k := by
  have z := a.deep h k
  have w : Flow.site i (index i (q k))=Bridge.marker (q k) := by
    unfold Flow.site index
    omega
  have d : 94+k≤index i (q k) := by unfold index;omega
  have u (n : Nat) : t+n≤Flow.date x j i t n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have f := Flow.increasing x j i t n
      omega
  refine ⟨w,d,?_,?_,v.chain.handoff _⟩
  · have := u (index i (q k))
    omega
  have p := v.chain.issued (index i (q k))
  rw [w] at p
  exact p

theorem sourceLow (rs ss : List Order) (r : Order) :
    79≤source (rs++r::ss) rs.length := by
  simp only [source,position,offset,List.length_append,List.length_cons]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return

import Rule30.HiddenTileHollyApexFilter
import Rule30.HiddenTileHollyApexRetry
import Rule30.TagRelayApexBridgeCompile
import Rule30.TagRelayApexPeriod

/-! Every qualified attempt has both a spatial 0110 flag at tick
662 of that command and a high at site −884 at tick 2115. Sliding
the fixed probe by one tick at a time has exactly the prescribed
starts, including across command boundaries. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.TagRelay.Sixteen.Switch (Table)
open Stream (clock)

def program (f : Feed) (m : Mask) : Stream.Program := fun k => Bridge.compile (apply f m k)
def supply (f : Feed) (m : Mask) (k : Nat) := Stream.tape (program f m) k
def Visit (x : Row) (f : Feed) (m : Mask) (k : Nat) (v : Nibble) :=
  Ready x (supply f m k) (phase v)
def Start (x : Row) (f : Feed) (m : Mask) (r : Active) := Visit x f m 0 (here f m r 0)

variable {x y : Row} {i v : Nibble} {f : Feed} {m : Mask} {r : Active} {k t : Nat}

theorem bridgeGood (b : Table) (g : Ready x ((Bridge.compile b).tape y) i) : Good x i := by
  let s := Bridge.script b
  have a : Bridge.gap s=43639 := by
    rw [Bridge.gap,show Sixteen.Switch.distance s=42240 from
      (Sixteen.Switch.geometry (Bridge.target b)).2]
  exact fun _ l => Beacon.hears (r:=Cross.reader) (n:=Bridge.gap s)
    (y:=Cross.supply (Sixteen.Switch.issue s (Lift.supply y))) g (by omega)
    (by unfold last at l;omega)

theorem bridgeRead (b : Table) (g : Ready x ((Bridge.compile b).tape y) (phase i)) :
    run x 662 (-641)=decide (i=14) ∧ flag (run x 662)=decide (i=15) ∧
      raw (run x 662)=i.val := by
  let s := Bridge.script b
  exact display (y:=Cross.reader.arm plan west (Bridge.gap s)
    (Cross.supply (Sixteen.Switch.issue s (Lift.supply y)))) g

theorem Visit.active (g : Visit x f m k v) :
    Ready x ((Bridge.compile (apply f m k)).tape (supply f m (k+1))) (phase v) :=
  ⟨g.base.trans (Stream.installed (program f m) k),g.word⟩

theorem Visit.good (g : Visit x f m k v) : Good x (phase v) := bridgeGood _ g.active

theorem Visit.bit (g : Visit x f m k v) : run x 2115 sensor=decide (v=15) := by
  rw [g.good 2115 (by decide)]
  exact (by decide +kernel : ∀a : Nibble,Fixed.tone (phase a) 2115=decide (a=15)) v

theorem Visit.fields (g : Visit x f m k v) :
    run x 662 (-641)=decide (v=14) ∧ flag (run x 662)=decide (v=15) ∧
      raw (run x 662)=v.val := bridgeRead _ g.active

theorem Visit.next (g : Visit x f m k (here f m r k)) :
    Visit (run x length) f m (k+1) (here f m r (k+1)) := by
  have a := Bridge.update _ g.active
  rw [advances] at a
  exact a

theorem Visit.rejoin (g : Visit x f m k v) (e : v=13 ∨ v=15) (h : queue f r k=[]) :
    Visit (run x length) f m (k+1) (here f m r (k+1)) := by
  have a := Bridge.update _ g.active
  rw [recover h v e] at a
  exact a

theorem Visit.alarm (g : Visit x f m k (here f m r k)) (l : t<length) :
    detected x t ↔ (queue f r k=[] ∧ m k=true) ∧ t=2109 := by
  rw [g.good.exact g.next.good.blank l,Repeater.alarm,hit]

theorem visit (g : Start x f m r) (k : Nat) :
    Visit (run x (length*k)) f m k (here f m r k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next

theorem pulses (g : Start x f m r) (k : Nat) :
    (flag (run x (length*k+662))=true ↔ queue f r k=[] ∧ m k=true) ∧
    (run x (length*k+2115) sensor=true ↔ queue f r k=[] ∧ m k=true) := by
  rw [run_add,run_add x,(visit g k).fields.2.1,(visit g k).bit,decide_eq_true_eq,hit]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem within (g : Start x f m r) (k : Nat) (l : t<length) :
    detected x (length*k+t) ↔ (queue f r k=[] ∧ m k=true) ∧ t=2109 := by
  rw [shift]
  exact (visit g k).alarm l

theorem rolling (g : Start x f m r) (t : Nat) :
    detected x t ↔ ∃k,t=length*k+2109 ∧ queue f r k=[] ∧ m k=true := by
  constructor
  · intro w
    have h := Nat.div_add_mod t length
    have l : t%length<length := Nat.mod_lt _ (by decide)
    obtain ⟨a,b⟩ := (within g (t/length) l).mp (h.symm ▸ w : detected x (length*(t/length)+t%length))
    exact ⟨_,h.symm.trans (congrArg _ b),a⟩
  rintro ⟨k,rfl,z⟩
  exact (within g k (by decide)).mpr ⟨z,rfl⟩

end Rule30.TagRelay.Apex.Repeater

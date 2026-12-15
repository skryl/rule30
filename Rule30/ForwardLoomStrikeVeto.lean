import Rule30.ForwardLoomStrikeTrigger

/-! In contrast to a later head seen from an earlier posting
detector, changing this first marked head alone suppresses the
alarm. Creation on the opposite input also uses one pin. -/
namespace Rule30.SparseTag.Strike
open Offset (raw chosen)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open ForwardLoom.Scale (detector)

variable (d m n : Nat) (b : Bool)

def altered : Row := fun i => edit d m n b (i+↑(station d m n).ticks)

theorem rightmost :
    Rightmost (altered d m n b) ((clock d m n b).row (age d (m+n)))
      ((clock d m n b).tap (address d (m+n)+1)) := by
  have h (i : Int) : (clock d m n b).row (age d (m+n)) i=
      run (start d m n b) (station d m n).ticks (i+↑(station d m n).ticks) := by
    rw [Clock.row,Ruler.frame,(actual d m n b).1]
    rfl
  have a := (actual d m n b).2.1
  constructor
  · rw [altered,h,a]
    exact (single ..).mpr rfl
  intro i hi
  rw [altered,h]
  exact Classical.byContradiction fun e => by have := (single ..).mp e;omega

theorem noHigh (h : chosen m n) (f : m+b.toNat≠n+1) (i : Nat) (v : Bits) :
    (clock d m n b).parse (altered d m n b) i (true::v)=false := by
  have a : (clock d m n b).E+age d (m+n)=launch (address d (m+n)) (line (m+n)) := by
    change launch 0 (raw d m n b)+_ = _
    rw [(identity d m n b).mpr ⟨h,f⟩]
    exact arrival ..
  exact Clock.erased (w:=[false,false,false]++stream
    (beginLine (beta (m+n))++main (Offset.last (m+n)))) a (rightmost d m n b) i v

theorem veto (h : chosen m n) (f : m+b.toNat≠n+1) :
    let c := clock d m n b
    let s := station d m n
    let i := index d (m+n)
    c.tap (3*i+1)+↑s.ticks=s.point ∧
    (∀r,edit d m n b r≠run c.x s.ticks r ↔ r=s.point) ∧
    c.Mark program.size 3 (c.row s.age) ∧ ¬c.Mark program.size 3 (altered d m n b) ∧
    detector.eventually c.x ∧ ¬detector.eventually (edit d m n b) := by
  have a := (result d m n b).mpr f
  refine ⟨(actual d m n b).2.1,single d m n b,(reports d m n b).mpr ⟨h,f⟩,?_,a,
    ((either d m n b).mpr h).mp a⟩
  rintro ⟨j,v,_,g⟩
  rw [noHigh d m n b h f j v] at g
  cases g

theorem create (f : m+b.toNat=n+1) :
    let c := clock d m n b
    (∀ j s v,c.parse (c.row (age d (m+n))) j (s::v)=false) ∧
    ¬detector.eventually c.x ∧ detector.eventually (edit d m n b) := by
  have h := Offset.distinguish m n b f
  refine ⟨?_,fun u => (result d m n b).mp u f,?_⟩
  · intro j s v
    exact Bool.eq_false_iff.mpr fun z => ((isolation d m n b j s v).mp z).1.2 f
  exact Classical.byContradiction fun q => (result d m n b).mp (((either ..).mpr h).mpr q) f

end Rule30.SparseTag.Strike

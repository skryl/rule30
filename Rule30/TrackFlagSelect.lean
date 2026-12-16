import Rule30.TrackFlagMaskRay
import Rule30.TrackFlagWindow

/-! A single physical sample admits the right preparation on every
candidate start of the universal interpreter, including all other CM2
launches on this same unedited receiver orbit. The interval between
starts is described exactly. -/
namespace Rule30.TrackFlag.Mask
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Twin.Fixed (P nonempty)
open Fixed (counted)
open TrackBeacon (Word age)
open Scanner (grade)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def band (j : Nat) := 21+grade j
def size (q : Nat) (v : Word) := first q (band v.length)
def loaded (q : Nat) (b : Bool) (v : Word) := rig q b (size q v) (Weave.input v)

theorem enough (q : Nat) (v : Word) : (Weave.input v).length<size q v := by
  rw [Weave.length]
  refine Nat.lt_of_le_of_lt ?_ (distance q (band v.length))
  unfold band grade
  omega

theorem interval (q : Nat) (b : Bool) (v : Word) (t : Nat) :
    run (loaded q b v).x t (site q t)=true ↔ size q v≤t ∧ t<2*size q v := by
  rw [loaded,size,shines _ _ _ _ _ (enough q v),between _ _ _ (by unfold band;omega),double]

theorem body (q : Nat) (b : Bool) (v : Word) (j : Nat) (l : j<(Weave.input v).length) :
    (loaded q b v).x (2111084+↑(12*size q v+j:Nat))=(Weave.input v)[j] :=
  literal _ _ _ _ _ l

theorem rank {j k : Nat} : band j=band k ↔ j=k := by
  unfold band grade
  omega

theorem scaled (a : Mount) (j : Nat) :
    index a.q (a.stride*j)=(2^21*j).log2 := by
  rw [index,show a.stride*j=Schedule.period a.q*(2^21*j) by
    rw [Mount.stride,Schedule.round,show (2:Nat)^21=2*1048576 by decide];ac_rfl,
    Nat.mul_div_cancel_left _ (positive _)]

theorem launch (a : Mount) (v : Word) :
    index a.q (a.start P v)=band v.length := by
  rw [Mount.start,scaled,Scale.msb nonempty,Weave.length,band,grade,Scanner.size.property]
  omega

theorem atStart (q : Nat) (b : Bool) (u v : Word) :
    let a := loaded q b u
    run a.x (a.start P v) (site q (a.start P v))=true ↔ v.length=u.length := by
  intro a
  have g : index q (a.start P v)=band v.length := launch a v
  exact (shines q b _ _ _ (enough q u)).trans (by rw [g,rank])

theorem compare (q : Nat) (b : Bool) (m n : Nat) :
    let a := loaded q b (counted m)
    run a.x (a.start P (counted n)) (site q (a.start P (counted n)))=true ↔ n=m :=
  (atStart q b (counted m) (counted n)).trans Fixed.determined

end Rule30.TrackFlag.Mask

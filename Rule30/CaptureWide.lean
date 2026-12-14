import Rule30.CaptureRelation

/-!
Accumulate the parity of a selected relation on every generated
tuple in a prescribed run. Both the word width and the run length
are arbitrary. The same stationary alarm reports the accumulator.
-/
namespace Rule30.Capture.Wide
open Ruler Ruler.Tapped.Flow
open Scan (interval boundary digits generated digital)
open TritLatch (pulse)

structure Job where
  mode : Bool
  k : Nat
  prefixSize : Nat
  depth : Nat
  first : Nat
  lag : Nat
  count : Nat

namespace Job
variable (z : Job)

/-- Number of live bits in one candidate tuple. -/
def width := 2*(z.depth+1)
def level := z.prefixSize+z.depth
def candidates := generated z.mode z.k z.prefixSize
def raw := stored (phase z.k) z.prefixSize
def test := Relation.test z.candidates z.raw z.width z.lag
def start :=
  if z.raw (z.first+z.lag) z.width then z.first+2^z.width else z.first
def stream := shift (round (phase z.k) z.prefixSize z.start) (boundary z.level)
def cutoff := interval z.prefixSize*(z.lag+z.count)
def row := install z.stream z.cutoff true
def reports := time z.cutoff true
def reading (m : Nat) :=
  shift (frame z.row (interval z.prefixSize*m)) (axis z.cutoff true-boundary z.level)
def tuple (m : Nat) := word (digits z.mode (z.reading m) z.prefixSize) z.width
def register (m : Nat) := z.reading m (boundary z.level)

theorem visible (m : Nat) :
    ∀ i≥boundary z.level, z.reading m i=round (phase z.k) z.prefixSize (z.start+m) i := by
  intro i hi
  rw [reading,shift,frame,show axis z.cutoff true-boundary z.level+i+↑(interval z.prefixSize*m)=
    axis z.cutoff true+↑(interval z.prefixSize*m)+(i-boundary z.level) by omega,
    row,source _ _ _ _ _ (by omega),stream,moving,shift,
    show boundary z.level+(i-boundary z.level)=i by omega,round,←add,round,interval,Nat.mul_assoc,
    Nat.mul_add 35,Nat.mul_add (period z.prefixSize)]

theorem value (m : Nat) : z.register m=z.raw (z.start+m) z.width := by
  rw [register,z.visible m _ (Int.le_refl _),raw,stored,input,boundary,address,level,width,
    show 2*(z.prefixSize+z.depth+1)=2*z.prefixSize+2*(z.depth+1) by omega]

theorem unchanged (m i : Nat) (hi : i<z.width) :
    z.candidates (z.start+m) i=z.candidates (z.first+m) i := by
  rw [start]
  split
  · rw [Nat.add_right_comm,show z.first+m+2^z.width=z.first+m+2^z.width*1 by simp]
    exact (digital _ _ _).stable hi _ _
  rfl

theorem computed (m : Nat) : z.tuple m=word (z.candidates (z.start+m)) z.width := by
  rw [tuple,word,word]
  congr 1
  funext i
  have lt := i.isLt
  change i.val<2*(z.depth+1) at lt
  let j := z.prefixSize+i.val/2
  have lo : j≤z.level := by unfold j level;omega
  have step : ∀ a≥boundary j,
      z.reading m a=round (phase z.k) z.prefixSize (z.start+m) a := by
    intro a ha
    apply z.visible
    by_cases e : j=z.level
    · rw [e] at ha;exact ha
    exact Int.le_trans (Int.le_of_lt (Tapped.order ruler (a:=2*(j+1))
      (b:=2*(z.level+1)) (by omega))) ha
  have v := Scan.raw_digits step z.mode (i:=i.val%2) (by omega)
  unfold candidates generated digits
  unfold digits at v
  rw [show 2*z.prefixSize+i.val=2*j+i.val%2 by unfold j;omega]
  exact v

theorem generated_word (m : Nat) : z.tuple m=word (z.candidates (z.first+m)) z.width := by
  rw [z.computed,word,word]
  congr 1
  funext i
  exact z.unchanged m _ i.isLt

theorem unique (m n : Nat) :
    z.tuple m=z.tuple n ↔ (z.first+m)%2^z.width=(z.first+n)%2^z.width := by
  have p : Digital z.candidates := digital _ _ _
  rw [z.generated_word,z.generated_word,←p.prefix_mod]
  constructor
  · intro e i lt
    rw [←bit_word (z.candidates (z.first+m)) lt,e,bit_word _ lt]
  intro e
  rw [word,word]
  congr 1
  funext i
  exact e _ i.isLt

theorem select (x y : List Bool) (u : x.length=z.width) (v : y.length=z.width)
    (ne : x≠y) : ∃ lag<2^z.width,
      ({z with lag:=lag} : Job).test x ≠ ({z with lag:=lag} : Job).test y :=
  Relation.separates z.candidates z.raw z.width (digital _ _ _) (changing _ _) u v ne

theorem compare (m : Nat) :
    (z.register (z.lag+m) ^^ z.register (z.lag+m+1))=z.test (z.tuple m) := by
  rw [z.value,z.value,z.computed,test,
    Relation.current z.candidates z.raw z.width (digital _ _ _) (changing _ _),Relation.delta,
    show z.start+(z.lag+m)=z.start+m+z.lag by omega,
    show z.start+(z.lag+m+1)=z.start+m+z.lag+1 by omega]

def parity : Nat → Bool
  | 0 => false
  | m+1 => parity m ^^ z.test (z.tuple m)

theorem blank : z.register z.lag=false := by
  rw [z.value,start]
  split
  · rename_i h
    rw [Nat.add_right_comm]
    have a : Digital z.raw := changing _ _
    rw [a,h];rfl
  rename_i h
  exact Bool.eq_false_iff.mpr h

theorem accumulation (m : Nat) : z.register (z.lag+m)=z.parity m := by
  induction m with
  | zero => exact z.blank
  | succ m ih =>
    rw [parity,←ih,←z.compare,←Nat.add_assoc]
    simp

theorem all_states (s : Nat) :
    z.register (s+2^z.width)= !z.register s := by
  rw [z.value,z.value,← Nat.add_assoc]
  exact changing _ _ _ _

theorem gate : frame z.stream z.cutoff 0=z.parity z.count := by
  rw [←z.accumulation,register,reading,shift,cutoff,row]
  rw [show axis (interval z.prefixSize*(z.lag+z.count)) true-boundary z.level+boundary z.level=
    axis (interval z.prefixSize*(z.lag+z.count)) true by omega]
  have s := source z.stream z.cutoff true z.cutoff 0 (by decide)
  rw [Int.add_zero] at s
  exact s.symm

theorem capture (t : Nat) :
    pulse.fires (run z.row t) ↔
      z.reports≤t ∧ (t-z.reports)%17=0 ∧ z.parity z.count=true := by
  rw [row,fires,z.gate];rfl

theorem eventually : pulse.eventually z.row ↔ z.parity z.count=true := by
  rw [row,eventual,z.gate]

def format : Capture.Job :=
  ⟨z.stream,z.cutoff,true,(20-boundary z.level).toNat⟩

theorem outside (i : Nat) :
    z.format.data (z.format.width+i : Nat)=Scan.periodB.read i := by
  rw [format]
  dsimp only
  rw [stream,shift,round,phase_step,Scan.pad]
  have neg : boundary z.level<0 := Int.lt_of_lt_of_le (unbounded _) (by omega)
  rw [show boundary z.level+↑((20-boundary z.level).toNat+i:Nat)=20+↑i by omega]
  exact Ruler.finite _ _ (by omega)

end Job

def encoding (plan : List Bool → Job) := Capture.Job.encoding Scan.periodB (fun w => (plan w).format)

theorem encoded (plan : List Bool → Job) (w : List Bool) :
    (encoding plan).row w=(plan w).row :=
  Capture.Job.encoded _ _ _ (plan w).outside

end Rule30.Capture.Wide

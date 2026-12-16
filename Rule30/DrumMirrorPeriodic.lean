import Rule30.DrumMirrorInfinite
import Rule30.PulseCycle

/-! Every eventually periodic autonomous script has an ultimately
periodic western tail. One fixed periodic-background installation for
each constant wait handles any sequence of controlled triples. -/
namespace Rule30.DrumMirror.Rail.Infinite
open Recurrent (frame)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p q : Bool} {f g : Plan} {i k : Nat}

theorem left (f : Plan) (i : Nat) (j : Int) (h : j<0) :
    frame (origin true f) (3*epoch f i) j=material true f i j := by
  exact (atFrame f i (-j).toNat).tape j (by
    rw [length_tape]
    have d := length f i (-j).toNat
    omega) h

theorem repeated (h : ∀ j,i≤j → f (j+k)=f j) :
    material true f (i+k)=material true f i := by
  have e (j n : Nat) (l : i≤j) : segment f (j+k) n=segment f j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [segment,segment,h j l,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  rw [material,material,e _ _ (Nat.le_refl _)]

theorem later (f : Plan) (i k : Nat) : epoch f i+k≤epoch f (i+k) := by
  have a (rs vs : List Request) : elapsed (rs++vs)=elapsed rs+elapsed vs := by
    induction rs with
    | nil => simp [elapsed]
    | cons r rs ih => rw [List.cons_append,elapsed,elapsed,ih,Nat.add_assoc]
  rw [epoch,epoch,split,a,Nat.zero_add]
  exact Nat.add_le_add_left (length f i k) _

theorem ordinaryClock (f : Plan) (i : Nat) (j : Int) :
    Ruler.frame (row true f) (39*epoch f i) j=
      frame (origin true f) (3*epoch f i) (j+7+57*(epoch f i:Int)) := by
  rw [Ruler.frame,row,shifted,frame]
  congr 1 <;> omega

theorem periodic (pos : 0<k) (h : ∀ j,i≤j → f (j+k)=f j) :
    eventuallyRepeats (row true f) := by
  have l := later f i k
  apply half_period (39*epoch f (i+k)) (39*epoch f i) (57*(epoch f (i+k)-epoch f i))
    (-7-57*(epoch f (i+k):Int)) (by omega)
  intro j hj
  rw [ordinaryClock,ordinaryClock,
    show j+↑(57*(epoch f (i+k)-epoch f i):Nat)+7+57*(epoch f i:Int)=
      j+7+57*(epoch f (i+k):Int) by omega,
    left f (i+k) _ (by omega),left f i _ (by omega),repeated h]

theorem same (h : ∀ i, script p (f i)=script q (g i)) : row p f=row q g := by
  have e (i n : Nat) : tape p (segment f i n)=tape q (segment g i n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [segment,segment,tape,tape,h,ih]
  funext j
  rw [row,shift,origin,material,row,shift,origin,material,e]

theorem common (h : ∀ i,(f i).delay=(g i).delay) : row false f=row false g := by
  apply same
  intro i
  rw [script,script,h]
  rfl

def task (d : Nat) (w : Nat → Fin 8) : Plan := fun i => ⟨d,w i⟩

def base (d : Nat) : Row := row true (task d (fun _ => 1))

theorem oneBase (d : Nat) (w : Nat → Fin 8) : row false (task d w)=base d := by
  apply same
  intro i
  rw [script,script,show incoming true (task d (fun _ => 1) i).data=incoming false 1 by
    change incoming true 1=incoming false 1;decide +kernel]
  rfl

theorem base_periodic (d : Nat) : eventuallyRepeats (base d) :=
  periodic (i:=0) (k:=1) (f:=task d (fun _ => 1)) (by decide) (fun _ _ => rfl)

theorem fixedBase (d : Nat) :
    ∃ x : Row, eventuallyRepeats x ∧ (∀ j : Int, 19≤j → x j=false) ∧
      ∀ (w : Nat → Fin 8) (i : Nat) (k : Fin 3),
        read (drive (shift x 7) (segment (task d w) 0 i)) ((task d w) i) k=
          (w i).val.testBit k.val := by
  refine ⟨base d,base_periodic d,east true _ ,?_⟩
  intro w i k
  rw [← oneBase d w]
  exact controls (task d w) i k

end Rule30.DrumMirror.Rail.Infinite

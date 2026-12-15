import Rule30.DoubleRelayWatchClockInput
import Rule30.CompassQueueFlareColumnThree
import Rule30.CompassQueueFlareKeyPrepare
import Rule30.CompassQueueFlareKeyToggle

/-!
The nearest compatible Flare key for a specified reading time.
The lower bound applies to every opening of either polarity on
the same phase of the period-143 background at site nine.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare

def index (t : Nat) := 10+8*t-11*((2*t+2)/3)
def pin (t : Nat) := Key.tap (index t)
def lag (t : Nat) := 53+26*index t
def date (t : Nat) := t+lag t

theorem bounds (t : Nat) :
    (index t+3*t)%11=10 ∧
    26*↑t+140≤3*Key.address (index t) ∧
    3*pin t≤26*↑t+477 ∧
    3*date t≤55*t+939 := by
  unfold date lag pin Key.tap Key.address gate index
  omega

private theorem distinct :
    ∀ j : Fin 143, (∀ k : Fin 7, bit (↑j.val+↑k.val)=bit k.val) → j.val=0 := by
  decide +kernel

private theorem align {x : Row} {a d p q : Int} (f : Base x a p) (g : Base x d q) :
    (p-a)%143=(q-d)%143 := by
  let j : Fin 143 := ⟨((p-a-(q-d))%143).toNat,by omega⟩
  have u : (j.val:Int)=(p-a-(q-d))%143 := by dsimp [j];omega
  have e : j.val=0 := by
    apply distinct
    intro k
    let i := (↑k.val-(q-d)-min a d)%143+min a d-143
    have s := f i (by unfold i;omega)
    have r := g i (by unfold i;omega)
    rw [same (i:=(j.val:Int)+↑k.val) (j:=p+(i-a)) (by unfold i;omega),
        same (i:=(k.val:Int)) (j:=q+(i-d)) (by unfold i;omega)]
    exact s.symm.trans r
  omega

variable {x : Row} {t n : Nat} {b : Bool}

theorem minimal (s : Base x (site 0) 47) (h : Key.Open (run x t) n b) : index t≤n := by
  have r := align s (Back.past (Key.base h))
  have phase : (n+3*t)%11=10 := by unfold Key.address gate site at r;omega
  obtain ⟨a,j,p,e⟩ := Key.displacement h
  have d : 9≤a := by
    obtain ⟨z,g,u⟩ := Key.boundary p
    have c := align s g
    by_cases f : 9≤a
    · exact f
    exact False.elim (u ((s a (by unfold site;omega)).trans (same (by omega))))
  have v : Key.correction j≤21 := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index b)=0 by cases b <;> rfl] at e
  unfold Key.address gate at e
  unfold index
  omega

theorem armed (h : Key.Open (run x t) (index t) b) : Armed x (site 0) := by
  have a : Base x (site 0) 47 :=
    Key.exterior h (by have := (bounds t).2.1;omega) (bounds t).1
  obtain ⟨s,j,p,e⟩ := Key.displacement h
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index b)=0 by cases b <;> rfl] at e
  have far : 13≤s := by have := (bounds t).2.1;omega
  have v (i : Int) (hi : i<13) : x i=bit (47+(i-site 0)) := by
    rw [p.1 _ (by omega),same (i:=Key.phase j+(i-s)) (j:=Key.phase j+(i-143-s)) (by omega),
      ←p.1 (i-143) (by omega),a _ (by unfold site;omega)]
    exact same (by omega)
  refine ⟨a,?_⟩
  change Center.Reverse.word x 9 4 = 8
  rw [Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,
    Center.Reverse.word,v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  decide

theorem nearest (x : Row) (t : Nat) (b : Bool) :
    let z := Key.load x t (index t) b
    Armed z (site 0) ∧ Key.Open (run z t) (index t) b ∧
    (∀ i, pin t-↑t≤i → z i=x i) ∧
    ∀ n, ∀ y : Row, Base y (site 0) 47 → Key.Open (run y t) n b → index t≤n := by
  have h := Key.opens x t (index t) b
  exact ⟨armed h,h,fun i hi => Key.saved x t (index t) b 0 i (by unfold pin at hi;omega),
    fun _ _ u e => minimal u e⟩

end Rule30.Two.Feedback.Five.Watch.Window

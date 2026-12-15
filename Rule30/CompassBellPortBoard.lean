import Rule30.CompassBellBridgeLaunch
import Rule30.CompassBellPortRead
import Rule30.CompassBellProgram

/-!
Write arbitrary extra information under the 416-tick gate. The
last high bit is stored by the same placement rule as the data.
The right exterior, including the first twelve blank rays, is
independent of the message.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Ruler (frame)
open Pulse (Word)
open Plan (Target)

def base : Lane := ⟨-12,416,Bridge.seed⟩

theorem ready : base.Ready :=
  ⟨Bridge.reset,rfl,fun i hi => Bridge.edge.2 _ (by change i< -12 at hi; omega)⟩

def board (d : Word) := (base.write d).put true
def margin (d : Word) := (-(board d).a).toNat
def master (d : Word) : Row := (board d).x

variable (d : Word)

theorem made : (board d).Ready := (ready.write d).put true

theorem bounds : 13≤margin d ∧ margin d≤15+3*d.length ∧ (board d).a= -↑(margin d) := by
  have b := base.write_range d
  have e := (base.write d).put_range true
  change (-12:Int)-3*↑d.length≤(base.write d).a ∧ (base.write d).a≤ -12 at b
  unfold margin board
  omega

theorem placed (i : Int) (hi : (base.write d).a≤i) :
    master d i=(base.write d).x i :=
  (base.write d).put_above true i hi

theorem upper (i : Int) (hi : -12≤i) : master d i=Bridge.seed i := by
  have l := (base.write_range d).2
  have a : base.a≤i := hi
  rw [placed _ _ (by omega),base.write_above d i a]
  rfl

theorem edge : Center.Edge (master d) (-↑(margin d)) := by
  rw [←(bounds d).2.2]
  exact ⟨(base.write d).put_bit true,(made d).2.2⟩

theorem screenAt (t : Nat) (i : Int) (hi : -12≤i) :
    frame (master d) t i=frame Bridge.seed t i :=
  Ruler.same (upper d) t i hi

def guard (x : Row) :=
  x 0 && decide (∀ i : Fin 12, x (-↑i.val-1)=false)

theorem guard_iff (t : Nat) : guard (frame (master d) t)=true ↔ 416 ∣ t := by
  rw [guard,Bool.and_eq_true,decide_eq_true_eq,←Bridge.phase]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨?_,by rwa [←screenAt d t 0 (by decide)]⟩
    intro i hi lo
    specialize h ⟨(-i-1).toNat,by omega⟩
    dsimp only at h
    rw [show -(↑(-i-1).toNat:Int)-1=i by omega,screenAt _ _ i (by omega)] at h
    exact h
  rintro ⟨a,h⟩
  refine ⟨(screenAt d t 0 (by decide)).trans h,fun i => ?_⟩
  rw [screenAt _ _ _ (by omega),a _ (by omega) (by omega)]

def wait (x : Row) := Odometer.first (fun i => guard (frame x i)) 415

theorem aligned (t : Nat) : 416 ∣ t+wait (frame (master d) t) := by
  let k := (416-t%416)%416
  have e : wait (frame (master d) t)=k := by
    apply Tally.found (by unfold k; omega)
    · dsimp only
      rw [←Ruler.add,guard_iff]
      unfold k
      omega
    intro i hi
    dsimp only
    rw [←Ruler.add,←Bool.not_eq_true,guard_iff]
    unfold k at hi
    omega
  rw [e]
  unfold k
  omega

def scan (n : Nat) (x : Row) :=
  (base.view (frame x (wait x))).read n

theorem preserved (t : Nat) {n : Nat} (bound : d.length≤n) :
    ∃ suffix, scan n (frame (master d) t)=d++suffix := by
  rw [scan,←Ruler.add]
  exact Lane.recovered ready d (placed d) (aligned d t) bound

end Rule30.Rotor.Front.Pair.Compass.Bell.Port

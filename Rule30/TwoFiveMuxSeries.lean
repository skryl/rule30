import Rule30.TwoFiveMux
import Rule30.DoubleTapeRhythmGate

/-!
The stationary period-143 multiplexer can hand off its actual output
at any selected strobe. All three successive polarities of every
earlier write, including those at the chosen strobe, are preserved.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Packet Routing Routing.Op
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm

def stop : Op := ⟨6,8,151,5⟩
theorem secure : stop.Safe := by constructor <;> decide +kernel
theorem leaves (y : Row) : Pair (stop.load y) := by
  have p : Has (stop.load y) (-8) 8 151 := (ready secure y).1
  exact ⟨(p 6 (by decide)).symm,(p 7 (by decide)).symm⟩

def ref (r : Row) := mount r (-9)
def output (r : Row) (n : Nat) := signal (ref r) (-9) n

def tape (n : Nat) (y : Row) := load n (stop.load y)

private theorem field {x : Row} (h : Core x (-9)) : Has x (-11) 11 1208 := by
  have a : Has x (-11) 2 0 := by
    intro i hi
    rw [h.1 _ (by omega)]
    have e : ∀ i : Fin 2, (0:Nat).testBit i.val=
        Rotor.Front.Pair.Compass.Queue.Flare.bit (56+(-11+↑i.val- -9)) := by decide +kernel
    exact e ⟨i,hi⟩
  have b : Has x (-9) 9 302 := fun i hi => (h.2 i hi).symm
  exact a.append b

private theorem agree_word {x z : Row} {p n : Nat}
    (a : Has x (-↑n) n p) (b : Has z (-↑n) n p)
    (h : Meter.Same x z) (i : Int) (hi : -↑n≤i) : x i=z i := by
  by_cases e : i<0
  · have r := (a (i+n).toNat (by omega)).symm.trans (b _ (by omega))
    rwa [show -(n:Int)+↑(i+n).toNat=i by omega] at r
  exact h i (by omega)

theorem strobe {x y r : Row} {k n : Nat}
    (a : LeftEq x (tape n y)) (b : Meter.Same x r) (u : k≤n) :
    LeftEq (run x (11*k)) (tape (n-k) y) ∧
      Meter.Same (run x (11*k)) (run (ref r) (11*k)) := by
  induction k with
  | zero =>
    refine ⟨a,fun i hi => (b i hi).trans ?_⟩
    exact (mount.high r (-9) i (by omega)).symm
  | succ k ih =>
    obtain ⟨p,e⟩ := ih (by omega)
    have g : LeftEq (run x (11*k)) (rewind (tape (n-(k+1)) y)) := by
      rw [show n-k=n-(k+1)+1 by omega,tape,load] at p
      exact p
    have m := (mount.ready r (-9)).hold k
    rw [Nat.mul_succ,run_add,run_add]
    refine ⟨advance g (pair (leaves y) _),?_⟩
    intro i hi
    apply light_cone
    intro j lo _
    exact agree_word (entry g).2 (field m) e j (by change -11≤j;omega)

theorem seen {x y r : Row} {k n : Nat}
    (a : LeftEq x (tape n y)) (b : Meter.Same x r) (u : k≤n) :
    ∀ i : Int, -8≤i → run x (11*k) i=run (ref r) (11*k) i := by
  obtain ⟨p,e⟩ := strobe a b u
  have m := (mount.ready r (-9)).hold k
  intro i hi
  by_cases f : k<n
  · have g : LeftEq (run x (11*k)) (rewind (tape (n-(k+1)) y)) := by
      rw [show n-k=n-(k+1)+1 by omega,tape,load] at p
      exact p
    exact agree_word (entry g).2 (field m) e i (by change -11≤i;omega)
  rw [show n-k=0 by omega,tape,load] at p
  have h : Has (run x (11*k)) (-8) 8 151 := (readied secure p).1
  have z : Has (run (ref r) (11*k)) (-8) 8 151 :=
    (show Has _ (-11) (3+8) (Plan.Packed.join 1 3 0 151) from field m).split.2
  exact agree_word h z e i hi

theorem writes {x y r : Row} {k n : Nat}
    (a : LeftEq x (tape n y)) (b : Meter.Same x r) (u : k≤n) :
    run x (11*k+4) 0=(!output r k) ∧ run x (11*k+5) (-1)=output r k ∧
      run x (11*k+6) (-2)=(!output r k) := by
  have agree (t : Nat) (i : Int) (hi : -8≤i-t) :
      run x (11*k+t) i=run (ref r) (11*k+t) i := by
    rw [run_add,run_add]
    apply light_cone
    exact fun j lo _ => seen a b u j (by omega)
  have g := (mount.ready r (-9)).mux k
  rw [agree 4 0 (by decide),agree 5 (-1) (by decide),agree 6 (-2) (by decide)]
  exact ⟨g.2.1,rfl,g.2.2⟩

theorem consume {x y r : Row} {n : Nat}
    (a : LeftEq x (tape n y)) (b : Meter.Same x r) :
    LeftEq (stop.turn (run x (11*n))) y ∧
      stop.turn (run x (11*n)) 0=(!output r n) := by
  have p := (strobe a b (Nat.le_refl n)).1
  rw [Nat.sub_self,tape,load] at p
  have e := (writes a b (Nat.le_refl n)).2.2
  rw [run_add] at e
  exact ⟨(readied secure p).2,e⟩

end Rule30.Two.Feedback.Five.Mux

import Rule30.DoubleTapeStation

/-! The complete lower controller for a single gate. The two command
cards differ in exactly one cell. The target tape can be chosen before
learning either the control bit or the current state. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler Receiver.Wave.Dispatch Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def Down (x y : Row) := LeftEq (shift x (-5)) y
def stockWord := pack (fun i => stock 0 (-308+i)) 606
def base (y : Row) := Loop.load stockWord 303 303 y
def make (p : Bool) (y : Row) : Row := fun j =>
  if j< -17 then base y j else card p (j-5)
def poke (x : Row) (p : Bool) : Row := fun i => if i= -22 then p else x i

variable {x y : Row} {n : Nat} {a p q : Bool}

theorem make.pins (p : Bool) (h : Pins x n y) : Pins (make p x) (303+n) (make p y) := by
  intro i lo hi
  rw [make,make]
  split
  · exact Loop.load.pins _ _ _ (by decide : 303≤2*303) h i lo hi
  rfl

theorem make.raw (y : Row) (p : Bool) : make p y (-17)=p := by
  rw [make,if_neg (by decide)]
  cases p <;> decide

theorem make.same (y : Row) (p q : Bool) (i : Int) (neg : i<0) (ne : i≠ -17) :
    make p y i=make q y i := by
  rw [make,make]
  split
  · rfl
  have e (p q : Bool) (j : Fin 16) : card p (-21+j.val)=card q (-21+j.val) := by
    decide +revert +kernel
  have u := e p q ⟨(i+16).toNat,by omega⟩
  dsimp only at u
  rwa [show (-21:Int)+↑(i+16).toNat=i-5 by omega] at u

theorem Down.drive (l : Down x (make p y)) : Drive x p := by
  intro i lo hi
  have e := l (i+5) (by omega)
  rw [shift,show i+5+ -5=i by omega,make] at e
  split at e
  · have v := Loop.load.start (x:=base y) (v:=stockWord) (t:=303) (w:=303)
      (y:=y) (fun _ _ => rfl) (by decide) (i+308).toNat (by omega)
    rw [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(303:Nat)+↑(i+308).toNat=i+5 by omega,
      show (-308:Int)+↑(i+308).toNat=i by omega] at v
    exact (e.trans v).trans (by rw [layout,if_pos (by omega)])
  rwa [show i+5-5=i by omega] at e

private theorem base.full (y : Row) :
    Fits (base y) (-303) 606 stockWord ∧ LeftEq (Guarded.after (base y) 303 303) y := by
  have f : Fits (base y) (-303) 606 stockWord := by
    have v := (Loop.load.full (v:=stockWord) (t:=303) (y:=y)
      (x:=Loop.load stockWord 303 606 y) (fun _ _ => rfl)).1
    intro i hi
    have e := v i hi
    unfold base Loop.load shift
    rw [Loop.load,shift] at e
    rwa [show (-303:Int)+↑i+(↑(303:Nat)-2*↑(303:Nat))=
      -↑(2*303:Nat)+↑i+(↑(606:Nat)-2*↑(303:Nat)) by omega]
  exact ⟨f,Loop.load.endTape (v:=stockWord) (y:=y) (t:=303) (w:=303) (fun _ _ => rfl) f⟩

private theorem base.edge (y : Row) (t : Nat) (lt : t<303)
    (i : Int) (lo : -303≤i) (hi : i< -301) : frame (base y) t i=stock t (i-5) := by
  have eq : frame (base y) t i=frame (shift (stock 0) (-5)) t i := by
    apply light_cone
    intro j a b
    have v := (base.full y).1 (j+303).toNat (by omega)
    rw [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-303:Int)+↑(j+303).toNat=j by omega,
      show (-308:Int)+↑(j+303).toNat=j-5 by omega] at v
    exact v
  rw [eq,move,shift,phase,Nat.zero_add]
  rfl

theorem Arrival.lower (h : Arrival x q)
    (l : ∀ i< -303, shift x (-5) i=base y i) :
    Down (run x 303) y := by
  have all : ∀ u≤303, ∀ i< -303, frame (shift x (-5)) u i=frame (base y) u i := by
    apply Stride.clear
    · exact l
    intro u lt i lo hi
    rw [move,shift,h.border _ lt _ (by omega) (by omega),base.edge y _ lt i lo hi]
    rfl
  intro i hi
  have v := (base.full y).2 i hi
  rw [Guarded.after,shift,←all 303 (Nat.le_refl _) _ (by omega),move,shift,frame,
    show i+ -↑(303:Nat)+ -5+↑(303:Nat)=i+ -5 by omega] at v
  exact v

theorem Down.lower (l : Down x (make p y)) (h : Signal x a q) :
    Down (run x 303) y := by
  apply (l.drive.arrive h).lower
  intro i hi
  rw [l i (by omega),make,if_pos (by omega)]

theorem base.stock (y : Row) (i : Int) (lo : -303≤i) (hi : i<0) :
    base y i=stock 0 (i-5) := by
  have e := (base.full y).1 (i+303).toNat (by omega)
  rwa [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (-303:Int)+↑(i+303).toNat=i by omega,
    show (-308:Int)+↑(i+303).toNat=i-5 by omega] at e

theorem Down.send (l : Down x (make p y)) (h : Signal x a q) :
    Down (run x 303) y ∧ Mode (run x 303) (result p q) ∧
    run x 303 (-2)=(!(x (-22) && x (-2))) ∧ run x 303 (-1)=true := by
  have out := l.drive.next h
  rw [l.drive.read.1,h.read.1]
  exact ⟨l.lower h,out,out.read⟩

theorem Signal.poke (h : Signal x a q) (v : Bool) : Signal (poke x v) a q := by
  intro i hi
  rw [Station.poke,if_neg (by omega),h i hi]

theorem Down.poke (l : Down x (make p y)) (v : Bool) : Down (poke x v) (make v y) := by
  intro i hi
  rw [shift,Station.poke]
  by_cases e : i= -17
  · subst i
    rw [if_pos (by decide),make.raw]
  rw [if_neg (by omega)]
  exact (l i hi).trans (make.same y p v i hi e)

/-- The controller, its future contents and the old register are identical
in these trials. The one edited input site controls a physical NAND. -/
theorem pivotal (l : Down x (make p y)) (h : Signal x a true) (v : Bool) :
    Down (run (poke x v) 303) y ∧ Mode (run (poke x v) 303) (!v) := by
  have r := (l.poke v).send (h.poke v)
  exact ⟨r.1,by simpa [result] using r.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station

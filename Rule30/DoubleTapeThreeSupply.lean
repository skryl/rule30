import Rule30.DoubleTapeThreeArrival

/-!
Every key consumes 404 lower cells. The same lower tape supports all
three states. A literal edit at the station switches the reversal into
a merger while preserving every following command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Receiver.Wave.Dispatch Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def Down (x y : Row) := LeftEq (shift x (-2)) y
def stockWord := pack (fun i => stock 0 (-406+i)) 808
def base (y : Row) := Loop.load stockWord 404 404 y
def make (k : Key) (y : Row) : Row := fun j =>
  if j< -26 then base y j else card k (j-2)

variable {x y : Row} {n : Nat} {k : Key} {q : State} {p : Bool}

theorem make.pins (k : Key) (h : Pins x n y) : Pins (make k x) (404+n) (make k y) := by
  intro i lo hi
  rw [make,make]
  split
  · exact Loop.load.pins _ _ _ (by decide : 404≤2*404) h i lo hi
  rfl

theorem Down.drive (l : Down x (make k y)) : Drive x k := by
  intro i lo hi
  have e := l (i+2) (by omega)
  rw [shift,show i+2+ -2=i by omega,make] at e
  split at e
  · have v := Loop.load.start (x:=base y) (v:=stockWord) (t:=404) (w:=404)
      (y:=y) (fun _ _ => rfl) (by decide) (i+406).toNat (by omega)
    rw [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(404:Nat)+↑(i+406).toNat=i+2 by omega,
      show (-406:Int)+↑(i+406).toNat=i by omega] at v
    exact (e.trans v).trans (by rw [card,if_pos (by omega)])
  rwa [show i+2-2=i by omega] at e

theorem base.full (y : Row) :
    Fits (base y) (-404) 808 stockWord ∧ LeftEq (Guarded.after (base y) 404 404) y := by
  have f : Fits (base y) (-404) 808 stockWord := by
    have v := (Loop.load.full (v:=stockWord) (t:=404) (y:=y)
      (x:=Loop.load stockWord 404 808 y) (fun _ _ => rfl)).1
    intro i hi
    have e := v i hi
    unfold base Loop.load shift
    rw [Loop.load,shift] at e
    rwa [show (-404:Int)+↑i+(↑(404:Nat)-2*↑(404:Nat))=
      -↑(2*404:Nat)+↑i+(↑(808:Nat)-2*↑(404:Nat)) by omega]
  exact ⟨f,Loop.load.endTape (v:=stockWord) (y:=y) (t:=404) (w:=404) (fun _ _ => rfl) f⟩

private theorem base.edge (y : Row) (t : Nat) (lt : t<404)
    (i : Int) (lo : -404≤i) (hi : i< -402) : frame (base y) t i=stock t (i-2) := by
  have eq : frame (base y) t i=frame (shift (stock 0) (-2)) t i := by
    apply light_cone
    intro j a b
    have v := (base.full y).1 (j+404).toNat (by omega)
    rw [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-404:Int)+↑(j+404).toNat=j by omega,
      show (-406:Int)+↑(j+404).toNat=j-2 by omega] at v
    exact v
  rw [eq,move,shift,phase,Nat.zero_add]
  rfl

private theorem lower (a : Arrival x q) (l : ∀ i< -404, shift x (-2) i=base y i) :
    ∀ u≤404, ∀ i< -404, frame (shift x (-2)) u i=frame (base y) u i := by
  intro u
  induction u with
  | zero =>
    intro _ i hi
    rw [Ruler.origin,Ruler.origin,l i hi]
  | succ u ih =>
    intro le i hi
    have lo := ih (by omega)
    have a₀ := base.edge y u (by omega) (-404) (by decide) (by decide)
    have b := base.edge y u (by omega) (-403) (by decide) (by decide)
    have c := a.border u (by omega)
    have more : ∀ j≤ -404, frame (shift x (-2)) u j=frame (base y) u j := by
      intro j hj
      by_cases lt : j< -404
      · exact lo j lt
      rw [show j= -404 by omega,move,shift,a₀]
      exact c.1
    rw [Ruler.add,Ruler.add,tick,tick,lo _ hi]
    by_cases e : i= -405
    · rw [e,show (-405:Int)+1= -404 by decide,show (-405:Int)+2= -403 by decide,
        move,shift,shift,a₀,b]
      exact congrArg (fun z => frame (base y) u (-405) ^^ z) c.2
    rw [more _ (by omega),more _ (by omega)]

theorem Arrival.lower (a : Arrival x q) (l : ∀ i< -404, shift x (-2) i=base y i) :
    Down (run x 404) y := by
  intro i hi
  have v := (base.full y).2 i hi
  rw [Guarded.after,shift,←Three.lower a l 404 (Nat.le_refl _) _ (by omega),move,shift,frame,
    show i+ -↑(404:Nat)+ -2+↑(404:Nat)=i+ -2 by omega] at v
  exact v

theorem Down.lower (l : Down x (make k y)) (h : Mode x q) :
    Down (run x 404) y := by
  apply (l.drive.arrive h).lower
  intro i hi
  rw [l i (by omega),make,if_pos (by omega)]

theorem Down.send (l : Down x (make k y)) (h : Mode x q) :
    Down (run x 404) y ∧ Mode (run x 404) (next k q) :=
  ⟨l.lower h,l.drive.next h⟩

def gate (p : Bool) : Key := if p then 2 else 1
def poke (x : Row) (p : Bool) : Row := fun i => if i= -3 then p else x i

theorem Drive.pin (d : Drive x (gate p)) : x (-3)=p := by
  rw [d _ (by decide) (by decide)]
  cases p <;> decide

theorem Mode.poke (h : Mode x q) (v : Bool) : Mode (poke x v) q :=
  h.copy (fun _ _ => if_neg (by omega))

theorem Down.poke (l : Down x (make (gate p) y)) (v : Bool) :
    Down (poke x v) (make (gate v) y) := by
  intro i hi
  rw [shift,Three.poke]
  split
  · rw [show i= -1 by omega];cases v <;> rfl
  refine (l i hi).trans ?_
  rw [make,make]
  split
  · rfl
  have e (a b : Bool) (j : Fin 25) :
      card (gate a) (-28+j.val)=card (gate b) (-28+j.val) := by decide +revert +kernel
  have u := e p v ⟨(i+26).toNat,by omega⟩
  dsimp only at u
  rwa [show (-28:Int)+↑(i+26).toNat=i-2 by omega] at u

theorem switched (p : Bool) (q : State) :
    next (gate p) q=(if q=0 then 2 else if q=1 || p then 1 else 0) := by
  decide +revert +kernel

theorem pivotal (l : Down x (make (gate p) y)) (h : Mode x 2) (v : Bool) :
    Down (run (poke x v) 404) y ∧ Mode (run (poke x v) 404) (if v then 1 else 0) := by
  have r := (l.poke v).send (h.poke v)
  cases v <;> exact r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three

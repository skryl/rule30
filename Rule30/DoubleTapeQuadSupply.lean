import Rule30.DoubleTapeQuadArrival

/-!
A common preimage supplies stock to the packet collision and
leaves the requested continuation below the four-state station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Ruler Receiver.Wave.Dispatch Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def stockWord (d : Nat) :=
  pack (fun i => stock 0 (-↑(cells d)-2+i)) (2*time d)
def base (d : Nat) (y : Row) := Loop.load (stockWord d) (time d) (cells d) y
def fill (d : Nat) (y : Row) := shift (base d y) (-69)

variable {d n : Nat} {x y : Row} {q : State}

theorem space (d : Nat) : cells d≤2*time d := by unfold cells time;omega

theorem fill.pins (d : Nat) (h : Pins x n y) :
    Pins (fill d x) (cells d-69+n) (fill d y) := by
  intro i lo hi
  exact Loop.load.pins _ _ _ (space d) h (i+ -69) (by unfold cells at *;omega) (by omega)

theorem base.full (d : Nat) (y : Row) :
    Fits (base d y) (-↑(cells d)) (2*time d) (stockWord d) ∧
    LeftEq (Guarded.after (base d y) (time d) (cells d)) y := by
  have f : Fits (base d y) (-↑(cells d)) (2*time d) (stockWord d) := by
    have v := (Loop.load.full (v:=stockWord d) (t:=time d) (y:=y)
      (x:=Loop.load (stockWord d) (time d) (2*time d) y) (fun _ _ => rfl)).1
    intro i hi
    have e := v i hi
    unfold base Loop.load shift
    rw [Loop.load,shift] at e
    rwa [show -↑(cells d)+↑i+(↑(cells d)-2*↑(time d))=
      -↑(2*time d:Nat)+↑i+(↑(2*time d:Nat)-2*↑(time d)) by omega]
  exact ⟨f,Loop.load.endTape (v:=stockWord d) (y:=y) (t:=time d) (w:=cells d)
    (fun _ _ => rfl) f⟩

theorem base.raw (d : Nat) (y : Row) (j : Int) (lo : -↑(cells d)≤j)
    (hi : j< -↑(cells d)+2*↑(time d)) : base d y j=stock 0 (j-2) := by
  have v := (base.full d y).1 (j+↑(cells d)).toNat (by omega)
  rwa [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show -↑(cells d)+↑(j+↑(cells d)).toNat=j by omega,
    show -↑(cells d)-2+↑(j+↑(cells d)).toNat=j-2 by omega] at v

private theorem base.edge (d : Nat) (y : Row) (t : Nat) (lt : t<time d)
    (i : Int) (lo : -↑(cells d)≤i) (hi : i< -↑(cells d)+2) :
    frame (base d y) t i=stock t (i-2) := by
  have eq : frame (base d y) t i=frame (shift (stock 0) (-2)) t i := by
    apply light_cone
    intro j a b
    exact base.raw d y j (by omega) (by omega)
  rw [eq,move,shift,phase,Nat.zero_add]
  rfl

def Border (d : Nat) (x : Row) :=
  ∀ t, t<time d →
    frame x t (-↑(cells d)-2)=stock t (-↑(cells d)-2) ∧
    (frame x t (-↑(cells d)-2) || frame x t (-↑(cells d)-1))=
      (stock t (-↑(cells d)-2) || stock t (-↑(cells d)-1))

private theorem lower (a : Border d x)
    (l : ∀ i< -↑(cells d), shift x (-2) i=base d y i) :
    ∀ u≤time d, ∀ i< -↑(cells d), frame (shift x (-2)) u i=frame (base d y) u i := by
  intro u
  induction u with
  | zero =>
    intro _ i hi
    rw [Ruler.origin,Ruler.origin,l i hi]
  | succ u ih =>
    intro le i hi
    have lo := ih (by omega)
    have a₀ := base.edge d y u (by omega) (-↑(cells d)) (by omega) (by omega)
    have b := base.edge d y u (by omega) (-↑(cells d)+1) (by omega) (by omega)
    have c := a u (by omega)
    have more : ∀ j≤ -↑(cells d), frame (shift x (-2)) u j=frame (base d y) u j := by
      intro j hj
      by_cases lt : j< -↑(cells d)
      · exact lo j lt
      rw [show j= -↑(cells d) by omega,move,shift,a₀]
      exact c.1
    rw [Ruler.add,Ruler.add,tick,tick,lo _ hi]
    by_cases e : i= -↑(cells d)-1
    · rw [show i+1= -↑(cells d) by omega,show i+2= -↑(cells d)+1 by omega,
        move,shift,shift,a₀,b,show -↑(cells d)+1+ -2= -↑(cells d)-1 by omega,
        show -↑(cells d)+1-2= -↑(cells d)-1 by omega]
      exact congrArg (fun z => frame (base d y) u i ^^ z) c.2
    rw [more _ (by omega),more _ (by omega)]

theorem Border.lower (a : Border d x)
    (l : ∀ i< -↑(cells d), shift x (-2) i=base d y i) :
    Down (Guarded.after x (time d) (cells d)) y := by
  intro i hi
  have v := (base.full d y).2 i hi
  rw [Guarded.after,shift,←Quad.lower a l _ (Nat.le_refl _) _ (by omega),move,shift] at v
  rw [Guarded.after,shift,shift,show i+ -2+ -↑(cells d)=i+ -↑(cells d)+ -2 by omega]
  exact v

theorem Arrival.lower (a : Arrival d x q)
    (l : ∀ i< -↑(cells d), shift x (-2) i=base d y i) :
    Down (Guarded.after x (time d) (cells d)) y := Border.lower a.border l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad

import Rule30.TwoFiveRearmTransfer

/-! A command takes one true guard and one free bit. The compiled
prefix uses the arithmetic operand and geometric count alone.
Every negative ray at its exit receives the requested next tape. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front (shift move)
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction.Cascade (aim)
open Ruler (frame)
open Routing.Op (LeftEq Pins)

def target (d : Command) :=
  Transfer.template (Joint.low d.k d.a) (Joint.digits d.k d.a)

def grounded (d : Command) : Row := fun i =>
  if i=pin d.count+1 then true else control d.count i

def preset (d : Command) :=
  aim (grounded d) (target d) 184 (opening d.count) (18+16*d.k)

def program (d : Command) (y : Row) :=
  FromRay.install (preset d) d.ray d.ticks y

def tile (d : Command) (y : Row) := shift (program d y) (pin d.count)
def align (x : Row) (d : Command) := shift x (-(pin d.count))
def next (x : Row) (d : Command) := shift (frame (align x d) d.ticks) d.ray
def Command.cells (d : Command) : Nat := 5420+116352*d.count+16*d.k

theorem width (d : Command) : pin d.count=d.ray+d.cells := by
  unfold pin stop Command.cells Command.ray Transfer.floorRay
  omega

variable {x y z : Row} {d : Command} {k : Nat}

private theorem control_eq (d : Command) (j : Int) (lo : 184≤j) (hi : j<pin d.count) :
    preset d j=control d.count j := by
  rw [preset,aim.outside _ _ _ _ _ _ (by omega),grounded,if_neg (by omega)]

theorem present (d : Command)
    (e : ∀ j, d.ray≤j → j<pin d.count → x j=preset d j) (g : x (pin d.count+1)=true) :
    Loaded x d := by
  have lo : d.ray≤184 := by unfold Command.ray Transfer.floorRay;omega
  have a : Armed x d.count :=
    ⟨fun j l u => (e _ (by omega) u).trans (control_eq d j l u),g⟩
  have b : Armed (preset d) d.count := by
    refine ⟨control_eq d,?_⟩
    rw [preset,aim.outside _ _ _ _ _ _ (by unfold pin stop;omega),grounded,if_pos rfl]
  refine ⟨a,?_⟩
  intro j l u
  rw [Joint.length] at l
  by_cases high : 184≤j
  · rw [inlet,opening,Ruler.add,a.launch (Nat.le_refl _) j high u,Transfer.template.top _ _ j high]
  have same (i : Int) (hi : d.ray≤i) : blank x i=blank (preset d) i := by
    unfold blank
    split
    · exact light_cone (fun s low top => e _ (by omega) (by unfold pin stop;omega))
    rfl
  have equal : frame x (opening d.count) j=frame (preset d) (opening d.count) j := by
    rw [opening,Ruler.add x,Ruler.add (preset d),a.quiet _ (by unfold Direction.strike;omega) _ u,
        b.quiet _ (by unfold Direction.strike;omega) _ u]
    exact Ruler.same same _ _ l
  exact equal.trans (aim.correct _ _ _ _ _ _ (by unfold Transfer.floorRay at l;omega) (by omega))

theorem program.loaded (d : Command) (y : Row) : Loaded (program d y) d := by
  apply present
  · exact fun i lo _ => FromRay.high _ _ _ _ _ lo
  rw [program,FromRay.high _ _ _ _ _ (by rw [width];omega),
    preset,aim.outside _ _ _ _ _ _ (by unfold pin stop;omega),grounded,if_pos rfl]

theorem tile.load (l : LeftEq x (tile d y)) (g : x 1=true) :
    Loaded (align x d) d := by
  apply present
  · intro i lo hi
    rw [align,shift,l _ (by omega),tile,shift,show i+ -pin d.count+pin d.count=i by omega]
    exact FromRay.high _ _ _ _ _ lo
  rw [align,shift,show pin d.count+1+ -pin d.count=1 by omega,g]

theorem tile.send (l : LeftEq x (tile d y)) (g : x 1=true) :
    Step (align x d) d ∧ LeftEq (next x d) y ∧
    next x d 0=d.apply (x 0) ∧ next x d 1=true := by
  have h := tile.load l g
  have s := h.step
  refine ⟨s,?_,?_,?_⟩
  · have same (i : Int) (hi : i<pin d.count) :
        align x d i=program d y i := by
      rw [align,shift,l _ (by omega),tile,shift,show i+ -pin d.count+pin d.count=i by omega]
    intro i hi
    have r := h.1.lowerOutput (k:=d.k) (program.loaded d y).1 same (i+d.ray)
      (by unfold Command.ray;omega)
    rw [←show d.ticks=duration d.count d.k by rfl] at r
    rw [next,shift,r,program,FromRay.low _ _ _ _ _ (by omega),
      Int.add_sub_cancel]
  · have a := s.borrow
    rw [port,show align x d (pin d.count)=x 0 by rw [align,shift,show pin d.count+ -pin d.count=0 by omega]] at a
    rw [next,shift,Int.zero_add,a]
  rw [next,shift,Int.add_comm]
  exact s.guard

theorem shift_next (x : Row) (d : Command) :
    next x d=shift (frame x d.ticks) (-(d.cells:Int)) := by
  funext i
  rw [next,align,move,shift,shift,shift,width]
  congr 1
  omega

theorem tile.preserve (d : Command) (p : Pins y k z) :
    Pins (tile d y) (d.cells+k) (tile d z) := by
  let op := FromRay.wide (preset d) d.ray d.ticks
  have safe : op.Safe := by
    refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
    intro i j
    simp [Routing.Op.guard,op,Packet.agree,Routing.Op.reach,FromRay.wide,Plan.Packed.ones]
  have keep := Routing.Op.preserve safe p
  intro i lo hi
  rw [tile,tile,shift,shift,program,program,FromRay.install,FromRay.install]
  split
  · exact keep _ (by change -(↑(2*d.ticks+k:Nat):Int)≤_;rw [width];omega) (by omega)
  rfl

end Rule30.Two.Feedback.Five.Rearm

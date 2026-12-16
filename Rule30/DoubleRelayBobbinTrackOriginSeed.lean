import Rule30.DoubleRelayBobbinTrackContactSensor

/-! Place the finite master seed one preparation age to the east of the laboratory origin. Its western edge reaches site zero precisely when the translated Queue board is ready. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

def place (x : Row) (k : Int) : Row := fun i => x (i-k)

theorem evolve (x : Row) (k : Int) (t : Nat) :
    run (place x k) t=place (run x t) k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [Rule30.step,place,show i-1-k=i-k-1 by omega,show i+1-k=i-k+1 by omega]

def Tip (x : Row) (k : Int) := x k=true ∧ ∀i>k,x i=false

theorem Tip.next {x : Row} {k : Int} (a : Tip x k) (t : Nat) :
    Tip (run x t) (k+↑t) := by
  have h := Pulse.dark a.2 t
  refine ⟨h.1.trans a.1,fun i l => ?_⟩
  have z := h.2 (i-↑t) (by omega)
  rw [Ruler.frame,Int.sub_add_cancel] at z
  exact z

theorem Tip.unique {x : Row} {a b : Int} (h : Tip x a) (g : Tip x b) : a=b := by
  rcases Int.lt_trichotomy a b with y|y|y
  · exact False.elim (Bool.false_ne_true ((h.2 _ y).symm.trans g.1))
  · exact y
  exact False.elim (Bool.false_ne_true ((g.2 _ y).symm.trans h.1))

theorem unique {x : Row} {a b : Int} (h : Edge x a) (g : Edge x b) : a=b := by
  rcases Int.lt_trichotomy a b with y|y|y
  · exact False.elim (Bool.false_ne_true ((g.2 _ y).symm.trans h.1))
  · exact y
  exact False.elim (Bool.false_ne_true ((h.2 _ y).symm.trans g.1))

variable (p : CTS.Program) (w : Word)
local notation "T" => Queue.stamp p w
local notation "E" => Queue.stop p

def core := (Queue.panel p).e.seed
def seed := place (core p) T
def ready := run (seed p w) T

theorem left : Edge (core p) 0 := (Queue.panel p).e.start

theorem right : Tip (core p) E := by
  change Tip (HeadSplit.header (Queue.data p).length _) _
  exact ⟨by rw [HeadSplit.header,if_pos (.inr rfl)],HeadSplit.above _ _⟩

theorem west (t : Nat) : Edge (run (seed p w) t) ((T:Int)-↑t) := by
  apply Center.Edge.after
  refine ⟨?_,fun i g => (left p).2 _ (by omega)⟩
  rw [seed,place,Int.sub_self]
  exact (left p).1

theorem east (t : Nat) : Tip (run (seed p w) t) (E+↑T+↑t) := by
  apply Tip.next
  refine ⟨?_,fun i g => (right p).2 _ (by omega)⟩
  rw [seed,place,Int.add_sub_cancel]
  exact (right p).1

theorem placed : ready p w=place ((Queue.code p).row w) (2*↑T) := by
  rw [ready,seed,evolve,Queue.encoded,Queue.prepared]
  funext i
  simp only [place,core,Ruler.frame,show i-2*↑T+↑T=i-↑T by omega]

theorem raw (t : Nat) (i : Int) :
    run (ready p w) t (i+2*↑T)=run ((Queue.code p).row w) t i := by
  rw [placed,evolve,place,Int.add_sub_cancel]

end Rule30.DoubleRelay.Bobbin.Track.Origin

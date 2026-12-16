import Rule30.TagRelayHeadStream

/-! The 1184 contact may read an arbitrary function of the register.
After the contact use a certified 189-command return map on the two
waiting bits and the actual pin, including any changed pin. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Head (outlet replaceFirst)
open Fir (view)

structure Gate where
  control : Radix.Control
  bit : Toggle.Op
  pin : ∀{x y i}, Radix.Station.Round x i control y → run x 66987 1184=bit i

def keep (b : Bool) : Gate :=
  ⟨Head.Stream.old b,fun _ => b,fun {_ y i} h =>
    Head.Round.observed (p:=Head.Old.path b) (y:=y) (i:=i) h⟩
def shift : Gate :=
  ⟨Head.Stream.rotate,Hub.first,fun {_ y i} h =>
    Toggle.Round.pin (o:=Hub.first) (i:=i) (y:=y) h⟩

variable {x y : Row} {i : Value} {o : Toggle.Op} {f : Head.Return}

theorem outlet_for (i : Value) (o : Toggle.Op) (v : Bool) :
    entry (Toggle.target (Toggle.routeIn o i) v)=outlet (replaceFirst i v) := by
  rw [Toggle.routeIn]
  generalize o i=d
  decide +revert +kernel

def path (o : Toggle.Op) (f : Head.Return) : Head.Path where
  lead := Toggle.beforeGate o
  gate := Toggle.gate
  back := f.back
  src i := entry (Toggle.routeIn o i)
  dst i := outlet (replaceFirst i (o i))
  bit := o
  next i := f.next (replaceFirst i (o i))
  leadCost := Toggle.beforeCost _
  backCost := f.timing
  route := Toggle.beforeAction _
  showBit := fun {_ y i} h =>
    (Toggle.emit (i:=Toggle.routeIn o i) (y:=y) h).pin.trans (Toggle.atPin o i)
  cross := by
    intro x y i h
    have p := (Radix.Path.pin id o).step (y:=y) (i:=i) h
    have b := outlet_for i o (o i)
    rw [Radix.Three.target_eq] at b
    rw [←b]
    exact p
  leave := fun _ => f.action _

def readout (o : Toggle.Op) (f : Head.Return) : Gate where
  control := ⟨(path o f).stage,(path o f).next,by
    apply Head.Stream.path
    constructor
    · exact (Radix.Path.pin id o).west
    · exact fun a => (path o f).cross a
    intro x y z i r j t u v l d
    exact sameWest u.base v.base (by omega)⟩
  bit := o
  pin := fun {_ y i} h => Head.Round.observed (p:=path o f) (i:=i) (y:=y) h

theorem result (o : Toggle.Op) (f : Head.Return) (i : Value) :
    (readout o f).control.next i=f.next (replaceFirst i (o i)) := rfl

theorem force (h : Radix.Station.Round x i (readout o f).control y) (v : Bool) :
    Packet (run (Hub.replace (run x 66987) 1184 v) 2550) y (f.next (replaceFirst i v)) := by
  have g : Head.Round x i (path o f) y := h
  have s := (Toggle.emit (y:=load f.back y) (i:=Toggle.routeIn o i) g.sent).read v
  rw [Packet,outlet_for] at s
  have e : view (run (view (run x 66846) 1242) 141) (-60)=view (run x 66987) 1182 := by
    funext j;rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  have a : Hub.replace (view (run x 66987) 1182) 2 v=view (Hub.replace (run x 66987) 1184 v) 1182 := by
    funext j;simp only [Hub.replace,view,show (1182:Int)+j=1184 ↔ j=2 by omega]
  have b (w : Row) : view (run (view w 1182) 93) (-48)=view (run w 93) 1134 := by
    funext j;rw [Fir.view_run,view,view,view]
    congr 1 <;> omega
  rw [e,a,b] at s
  exact Head.recovery (p:=path o f) s (f.action _)

end Rule30.TagRelay.Veto

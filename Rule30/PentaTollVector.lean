import Rule30.PentaTollEmit
import Rule30.PentaTollWireFlip

/-! The first 16 turns read two independent literals. The next
744 turns print 62 arbitrary functions of the two bits. A final
map selects the wire value. The incoming state is irrelevant to
this computation. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Five (Device)
set_option Elab.async false
variable {x y : Row} {p : Pair} {b : Bool} {f : Label} {w : List Mask}

def retain : Five.State → Five.State := Binary.gateMap (fun _ d => d)
def fetch (p : Pair) := (Device.ask p.1).seq ((Device.map retain).seq (Device.ask p.2))
def issue (p : Pair) (w : List Mask) (f : Label) := (fetch p).seq (emit f first w)
def onWire (g : Pair → Bool) (p : Pair) := Wire.source (g p)
def time (k : Nat) := 343+156*k
def pos (k : Nat) : Int := -155-72*↑k
def vector (x : Row) (n : Nat) := (List.range n).map (fun k => run x (time k) (pos k))

theorem fetchCost (p : Pair) : (fetch p).cost=16 := by
  rw [fetch,Device.cost_seq,Device.cost_seq,Device.cost_map]
  rfl

theorem data (p : Pair) (b : Bool) : retain (Five.act p.1 (Binary.state b))=Binary.state p.1 := by
  rw [retain,Binary.gateMap,Binary.decoded]

theorem fetched (p : Pair) (b : Bool) : (fetch p).action (Binary.state b)=first p := by
  rw [fetch,Device.apply_seq,Device.apply_seq,Device.apply_map]
  change Five.act _ (retain (Five.act _ (Binary.state b)))=_
  rw [data]
  rfl

theorem pins (h : (fetch p).Live x y (Binary.state b)) :
    x (-1)=p.1 ∧ run x 169 (-79)=p.2 ∧ run x 169 (-75)=p.1 := by
  obtain ⟨q,r⟩ := h.split
  have z := r.split.2
  rw [Device.apply_map,Device.cost_map,show (Device.ask p.1).cost=3 by rfl,
    ←Recurrent.frame_add] at z
  change (Device.ask p.2).Live (Recurrent.frame x 13) y
    (retain (Five.act p.1 (Binary.state b))) at z
  rw [data] at z
  have a : Five.Live (Recurrent.frame x 13) [p.2] y (Binary.state p.1) := z
  exact ⟨(Device.Live.front h).1,a.command,(Binary.register (x:=Recurrent.frame x 13) z).1⟩

theorem offer (f : Label) (p : Pair) (w : List Mask) (b : Bool) :
    (issue p w f).action (Binary.state b)=f p := by
  rw [issue,Device.apply_seq,fetched]
  exact result initial _ _ _

theorem prints (h : (issue p w f).Live x y (Binary.state b)) : vector x w.length=written w p := by
  have r := h.split.2
  rw [fetched,fetchCost] at r
  have q := reads initial r
  have e (k : Nat) : observe (Recurrent.frame x 16) k=run x (time k) (pos k) := by
    rw [observe,frame,drift,Fir.view_run,Fir.view,←run_add,time,pos]
    congr 1 <;> omega
  rw [←q,output,funext e]
  rfl

structure Table where
  codes : List Mask
  size : codes.length=62
  flag : Pair → Bool

def Table.front (z : Table) (p : Pair) : Wire.Front :=
  ⟨issue p z.codes (onWire z.flag),by rw [issue,Device.cost_seq,fetchCost,cost,z.size]⟩

theorem Table.done (z : Table) (p : Pair) (b : Bool) :
    (z.front p).val.action (Binary.state b)=Wire.source (z.flag p) := offer _ _ _ _

end Rule30.Penta.Toll.Chart

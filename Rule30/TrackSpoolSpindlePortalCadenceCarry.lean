import Rule30.TrackSpoolSpindlePortalCadenceMemory

/-!
The previous OR output becomes part of the outgoing pulse.
A generated NOR cell travels into the active carry interval.
The data at even distances enables or suppresses the next change.
Odd-distance data receives the traveling bit directly.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence
open HeadContact (Train Clear)

def translate (x : Row) : Row := fun i=>x (i-4)
def record (a b : Bool) (n : Nat) := translate ((drive a b).phase n)
def sign (a b : Bool) (d : Nat) := (!(a || b)) ^^ decide (d%2=1)

theorem translated (x : Row) (t : Nat) :
    Ruler.frame (translate x) t=translate (Ruler.frame x t) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ t ih =>
    funext z
    rw [HeadPilot.tick,ih]
    unfold translate
    rw [HeadPilot.tick,show z+1-4=z-4+1 by omega,show z+2-4=z-4+2 by omega]

theorem emission (a b : Bool) (n : Nat) :
    Signal.Ready (record a b n) ∧ Signal.emitted (record a b n)=(!(a || b)) := by
  obtain ⟨u,v,w,z⟩ := header a b n
  refine ⟨⟨u,v⟩,?_⟩
  rw [Signal.emitted,HeadPilot.tick,Ruler.origin,localRule]
  change ((drive a b).phase n (-5) ^^
    ((drive a b).phase n (-4) || (drive a b).phase n (-3)))=_
  rw [v,w,z,Bool.or_comm]
  simp

private theorem valueOf {x : Row} {s : State} (h : Holds x 38 s) :
    Signal.emitted (translate x)=localRule s.c s.b s.a := by
  rw [Signal.emitted,HeadPilot.tick,Ruler.origin]
  change localRule (x (38-43)) (x (38-42)) (x (38-41))=_
  rw [h.read.2.2.2.1,h.read.2.2.1,h.read.2.1]

private theorem flips {x : Row} {s : State} (h : Holds x 38 s)
    (g : Drives x 38 pulse.reverse) :
    Signal.emitted (translate (Ruler.frame (experiment x 38) 12))=
    (!Signal.emitted (translate (Ruler.frame x 15))) := by
  rw [valueOf (h.trial g),valueOf (h.advance g)]
  exact (show ∀a b c,localRule (!a) b c=(!localRule a b c) by decide) _ _ _

theorem gateCause (a b : Bool) (k : Nat) :
    let x := (drive a b).seed
    let y := experiment (Ruler.frame x (120*k+105)) 38
    Signal.emitted (translate (Ruler.frame y 12))=
      (!Signal.emitted (record a b (k+1))) := by
  obtain ⟨w,h⟩ := installed (unit a b) (fun _=>false)
  have z := h.later (w.clock (8*k+8)) (by omega : 8*k+7≤8*k+8)
  have t := flips z (w.repeated (8*k+7)).supplies
  rw [←Ruler.add,show 15*(8*k+7)=120*k+105 by omega,
    show 120*k+105+15=120*(k+1) by omega] at t
  exact t

theorem clear (a b : Bool) (i m : Nat) :
    let e := drive a b
    let y := record a b (2^i*m)
    Clear y (-2) (e.distance i) ∧ y (-2-↑(e.distance i))=decide (m%2=1) := by
  let e := drive a b
  have f : e.site=(-6:Int) := rfl
  constructor
  · intro z l u
    exact e.clear i m (z-4) (by change (e.site-↑(e.distance i)<z-4);change (-2:Int)-↑(e.distance i)<z at l;omega) (by omega)
  dsimp only [record,translate]
  rw [show (-2:Int)-↑(e.distance i)-4=e.ray i by unfold Train.ray;omega]
  exact e.value i m

theorem odd (a b : Bool) (i m d : Nat) (l : (drive a b).distance i=2*d+1) :
    let e := drive a b
    let y := record a b (2^i*m)
    let old := decide (m%2=1)
    let out := Ruler.frame (e.phase (2^i*m)) (d+2) (e.ray i)
    out=(old ^^ sign a b (d+1)) ∧ Signal.trial y (d+1) (Signal.head (d+1))=(!out) := by
  obtain ⟨p,h⟩ := emission a b (2^i*m)
  obtain ⟨c,v⟩ := clear a b i m
  rw [l] at c
  rw [l,show (-2:Int)-↑(2*d+1:Nat)=Signal.head (d+1) by unfold Signal.head;omega] at v
  have u := Signal.odd p c
  have g := Signal.effectOdd p c
  have j : Signal.head (d+1)-4=(drive a b).ray i := by
    rw [Train.ray,l,show (drive a b).site=(-6:Int) by rfl];unfold Signal.head;omega
  rw [v,Signal.through,h,record,translated,translate,j] at u
  rw [record,translated,translate,j] at g
  exact ⟨u,g⟩

theorem even (a b : Bool) (i m d : Nat) (l : (drive a b).distance i=2*d) :
    let e := drive a b
    let x := e.phase (2^i*m)
    let y := translate x
    let old := decide (m%2=1)
    let out := Ruler.frame x (d+2) (e.ray i-1)
    Ruler.frame x (d+1) (e.ray i)=old ∧
    out=(Ruler.frame x (d+1) (e.ray i-1) ^^ (old || sign a b d)) ∧
    Signal.trial y (d+1) (Signal.head (d+1))=(out ^^ (!old)) := by
  obtain ⟨p,h⟩ := emission a b (2^i*m)
  obtain ⟨c,v⟩ := clear a b i m
  have d₀ : 0<d := by have := ((drive a b).bounds i).1;omega
  rw [l] at c
  rw [l,show (-2:Int)-↑(2*d:Nat)=Signal.side d by unfold Signal.side Signal.head;omega] at v
  have u := Signal.even p c d₀
  have g := Signal.effectEven p c d₀
  have t := Signal.stored p c d₀
  have j : Signal.head (d+1)-4=(drive a b).ray i-1 := by
    rw [Train.ray,l,show (drive a b).site=(-6:Int) by rfl];unfold Signal.head;omega
  have r : Signal.side d-4=(drive a b).ray i := by
    rw [Train.ray,l,show (drive a b).site=(-6:Int) by rfl];unfold Signal.side Signal.head;omega
  rw [v,Signal.through,h,record,translated,translated,translate,translate,j] at u
  rw [v,record,translated,translate,j] at g
  rw [v,record,translated,translate,r] at t
  exact ⟨t,u,g⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

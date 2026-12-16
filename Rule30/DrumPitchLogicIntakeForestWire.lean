import Rule30.DrumPitchLogicIntakeForestOrbit

/-! Every source can be tested by setting its actual lamp to a
specified value. The addressed input and all three downstream
lamps carry that value. The rear at the first and last sibling
retains the other independent bit, while the middle one has parity. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def edit (x : Row) (j : Nat) (t : Fin 3) (v : Bool) :=
  EdgeTrain.put (run x (4783+2106*j+234*Tree.outlet t))
    (-2197-972*(j:Int)-108*↑(Tree.outlet t)) v

def phaseFor (t : Fin 3) (v q : Bool) := if t=1 then xor q v else q

def Carries (x : Row) (j : Nat) (t : Fin 3) (i : Nat) :=
  Relay.data x j (Tree.outlet t)=Relay.input x i ∧
  ∀v,let y := edit x j t v
    run y (2106*(i-j)-(86+234*Tree.outlet t)) (-2161-972*(i:Int))=v ∧
    run y (2106*(i-j)-(86+234*Tree.outlet t)) (-2158-972*(i:Int))=phaseFor t v (Relay.phaseAt x j) ∧
    ∀s : Fin 3,run y (2106*(i-j)+234*Tree.outlet s-234*Tree.outlet t)
      (-2197-972*(i:Int)-108*↑(Tree.outlet s))=v

private theorem shiftedEdit (x : Row) (j : Nat) (t : Fin 3) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (Relay.scene x j) (Tree.block t)) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j t v) (18*↑(120+54*j+Tree.block t:Nat)) := by
  funext i
  rw [Relay.scene,←compose]
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  unfold Tree.block
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j i : Nat) (t : Fin 3) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (Relay.scene x j) (Tree.block t)) v)
    (53-Tree.block t+54*(i-j-1)))

private theorem position (x : Row) (j i : Nat) (m : Int) (t : Fin 3) (v : Bool) (l : j<i) :
    target x j i t v m=
    run (edit x j t v) (2106*(i-j)-(86+234*Tree.outlet t)) (m-2160-972*(i:Int)) := by
  rw [target,film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  unfold Tree.block Tree.outlet
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j i : Nat) (t s : Fin 3) (v : Bool) (l : j<i) :
    Penta.Tern.lamp (target x j i t v) (Tree.block s)=
    run (edit x j t v) (2106*(i-j)+234*Tree.outlet s-234*Tree.outlet t)
      (-2197-972*(i:Int)-108*↑(Tree.outlet s)) := by
  rw [Penta.Tern.lamp,target,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  unfold Tree.block Tree.outlet
  exact East.sameSite (by omega) (by omega)

private theorem childBits : ∀t : Fin 3,∀u v,
    let b := if t=1 then advance false (Delay.patch u v) else Delay.patch u v
    front b=v ∧ rear b=phaseFor t v (rear u) := by decide

theorem transfer (p : Delay.Schedule) (a c : Bool) (tail : Row) {P n : Nat} (hp : 4≤P)
    (t : Fin 3) (h : Through p P (marks P (child n t))) :
    Carries (row p a c tail) (marks P n) t (marks P (child n t)) := by
  have l : marks P n<marks P (child n t) := by
    rw [childrenAt,Tree.outlet]
    omega
  have w := h.prefix (Nat.le_of_lt l)
  have src := clock hp w
  have dst := clock hp h
  let x := row p a c tail
  let j := marks P n
  let i := marks P (child n t)
  constructor
  · have e := ((observed p a c tail j).2.2 (Tree.outlet t) (by unfold Tree.outlet;omega)).1
    rw [e,(marked p a c tail hp w).1,(marked p a c tail hp h).1,inherits,
      (by decide : ∀u,(Tree.outlet u%3==2)=true) t,Bool.and_true]
  intro v
  have z := ((stored p a c tail _).write src.2 t v).2.later (i-j-1)
  rw [show marks P n+1+(i-j-1)=i by unfold i j;omega,
    ←stepBy_add,Tree.revised,panel,src.1] at z
  have e := z.next.2
  have dv : p.live i=true := dst.2
  have dc : count p i=child n t := dst.1
  rw [visible,dv,(by decide : ∀u,Delay.visible true u=u),register,dc,children,edited,restored] at e
  have bits := childBits t (value (mk c a) n) v
  have f : target x j i t v (-1)=v := e.1.trans bits.1
  have q : target x j i t v 2=phaseFor t v (rear (value (mk c a) n)) := e.2.1.trans bits.2
  rw [position _ _ _ _ _ _ l] at f q
  dsimp only
  rw [(marked p a c tail hp w).2]
  refine ⟨(East.sameSite (by omega) (by omega)).trans f,
    (East.sameSite (by omega) (by omega)).trans q,?_⟩
  intro s
  have d := (e.2.2.2 (Tree.outlet s) (by unfold Tree.outlet;omega)).1
  rw [(by decide : ∀u,(Tree.outlet u%3==2)=true) s,Bool.and_true] at d
  exact (lamp x j i t s v l).symm.trans (d.trans bits.1)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest

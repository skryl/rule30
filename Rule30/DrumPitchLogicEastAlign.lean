import Rule30.DrumPitchLogicEastPath

/-! A nine-tick command changes the phase. Two standard turns finish
the conversion back to Pitch blocks without losing either operand.
The new pin and both columns lie on the original moving line. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East
open DrumMirror.Rail (Held check)
open Packet Plan.Packed
open Routing.Op (LeftEq readied)
open Two.Feedback.Control
open Rule30.DrumEast
open Recurrent (frame frame_add toggle)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

def bridge : Routing.Op := ⟨9,16,19160,8⟩
def turned (u : Data) := evolve (join 1 16 19160 (terminal u)) 9
def target (u : Data) : Label := [2,1,4,0][u.val]!
def restart : Ops := [9,10,17,8,2,13,7]
def pause : Ops := [6,9,10,4,7]

theorem shield : bridge.Safe :=
  ⟨by decide,by decide,by decide +kernel⟩

theorem verified : ∀u,
    check 20 (word (target u)) (Roll.plain 2) [(27,"1111111111111"),(20,"1111111111111")]
      34 (turned u)=true ∧
    verify 0 (entryState u) 3 restart (target u)=true ∧
    verify 0 (entryState u) 0 pause (entryState u)=true := by decide +kernel

/-- A common west for all initial and diagnostic data. -/
def source (y : Row) := Dense.load (Roll.plain 225) (Dense.load Lamp.approach
  ((Dense.cmd 153202).load (Dense.load path (bridge.load y))))

def exit (x : Row) (f : Bool) := bridge.turn (endRow (frame x 225) f)
def arrive (x : Row) (f : Bool) := frame (exit x f) 2

variable {x y : Row} {a b : Bool}

theorem send (h : LeftEq x ((Dense.cmd 153202).load y))
    (d : Has x 0 687 (Lamp.ready a b)) (f : Bool) :
    run x 8 11=a ∧ LeftEq (Lamp.exit x f) y ∧ Has (Lamp.exit x f) 0 680 (Lamp.sent a b f) := by
  obtain ⟨p,t⟩ := readied (Dense.shielded Carry.single) h
  have u : Held x [153202] 687 (Lamp.ready a b) := by
    refine ⟨?_,d⟩
    intro i lo hi
    have e := p (i+19).toNat (by change (i+19).toNat<19; change -↑(19*1:Nat)≤i at lo; omega)
    change _=x (-19+↑(i+19).toNat) at e
    change -↑(19*1:Nat)≤i at lo
    rw [show -19+↑(i+19).toNat=i by omega] at e
    exact e.symm
  have g := Lamp.emit u f
  refine ⟨g.1,?_,g.2.data⟩
  intro i hi
  have e : frame x 1 i=y i := by
    have v := t i hi
    change run x 13 (i+13-19)=_ at v
    rw [show i+13-19=i-6 by omega] at v
    exact v
  rw [←e,←Lamp.ordinary,Lamp.exit,Lamp.exit]
  apply light_cone
  intro j _ hj
  cases f with
  | false => rfl
  | true => simp [Lamp.trial,toggle,show j≠11 by omega]

theorem transport (h : LeftEq x (source y)) (d : Has x 0 710 (Lamp.start a b)) (f : Bool) :
    run (frame (frame x 225) 51) 8 11=a ∧ LeftEq (exit x f) y ∧
      Has (exit x f) 0 34 (turned (mk (xor a f) b)) := by
  rw [source] at h
  have e := DrumEast.progress h d (Roll.safePlain 225) (Lamp.loaded a b)
  rw [show (Roll.plain 225).length=225 by rfl] at e
  have r := DrumEast.progress e.1 e.2 Lamp.safeApproach (Lamp.positioned a b)
  rw [size.2] at r
  obtain ⟨lit,v,w⟩ := send r.1 r.2 f
  have s := DrumEast.progress v w protectedPath (decode a b f)
  rw [size.1] at s
  obtain ⟨cmd,q⟩ := readied shield s.1
  have c : Has (endRow (frame x 225) f) (-16) 16 19160 := cmd
  have z := (c.append s.2).after (m:=34) 9 (by decide)
  refine ⟨lit,q,?_⟩
  intro i lo
  rw [turned,z _ lo,exit,Routing.Op.turn]
  change run _ 9 (-16+9+↑i)=run _ 9 (0+↑i+9-16)
  exact congrArg (run (endRow (frame x 225) f) 9) (by omega)

variable {ys : List Nat} {u : Data} {n : Nat}

theorem waitFor (a : Held x (codes (loop pause n)++ys) 20 (entry u)) :
    Held (stepBy x (5*n)) ys 20 (entry u) ∧ Trace x 0 (5*n) 0 := by
  rw [←(packet u).1] at a
  have t := execute a (repeatCheck (verified u).2.2 rfl n)
  rw [loopLength (p:=pause) rfl,(packet u).1] at t
  exact t

def control (n : Nat) := Roll.plain 2 ++ (codes restart ++ codes (loop pause n))

theorem resume {f : Bool} (a : Held (exit x f) (control n++ys) 34 (turned u)) :
    let z := arrive x f
    Held (stepBy z (7+5*n)) ys 20 (entry u) ∧ Trace z 3 7 0 ∧ Trace (stepBy z 7) 0 (5*n) 0 := by
  rw [control,List.append_assoc,List.append_assoc] at a
  have e := a.pass (Roll.safePlain 2) (verified u).1
  obtain ⟨w,s⟩ := execute e (verified u).2.1
  rw [(packet u).1] at w
  obtain ⟨v,t⟩ := waitFor w
  dsimp only
  rw [stepBy_add]
  exact ⟨v,s,t⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East

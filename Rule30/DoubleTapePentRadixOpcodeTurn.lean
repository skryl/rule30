import Rule30.DoubleTapePentRadixOpcodeGate

/-! The generated command is the head input of the next tag
instruction. It is issued at site 4175. All six later contacts retain
the timing, location and meaning of the seven-contact station. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode
open Hub (first second third replace shift)
open Three (Pin output)
open Seven (rotate carryCode branchTape outputTape enable)
open Toggle (routeIn)
open Recurrent (frame)
open Fir (view)
open Ivy.Fifo (Word)

def beginTape (y : Row) := load front (block y)
def pending (v : Word) (y : Row) := Seven.stage carryCode (branchTape v y)
def nextTape (v : Word) (y : Row) := Seven.stage back (pending v y)
def payload (v : Word) (y : Row) := beginTape (nextTape v y)

theorem firstPath : Path 102 entering dest beginTape :=
  (Path.code front front_cost front_act).join blockPath

theorem secondPath :
    Path 102 dest (accepted (fun i => rotate (rotate i))) (Seven.stage back) :=
  Path.advance _ back_cost rotate first back_act

theorem readPath :
    Path 306 entering (accepted id) (fun y =>
      beginTape (Seven.stage back (Seven.stage carryCode y))) := by
  have a := (firstPath.join secondPath).join (Seven.forward _)
  have e : (fun i => rotate (rotate (rotate i)))=id := funext fun i => (Seven.rotated i).2.2
  rw [e] at a
  exact a

theorem checked (v : Word) : Path 792 entering (leaving (Seven.update v)) (payload v) :=
  ((readPath.join (Seven.enablePath v)).join (Seven.writePath v)).join (Seven.closePath _)

def control (v : Word) : Control := ⟨payload v,Seven.update v,checked v⟩
def Round (x : Row) (i : Value) (v : Word) (y : Row) := Station.Round x i (control v) y

def Wait (x : Row) (v : Word) (y : Row) (i : Value) :=
  Pin x 3578 (pending v y) first (rotate i)

def changed (x : Row) (b : Bool) := replace (run x 60489) 4175 b
def Command (x : Row) (b : Bool) :=
  Rule30.Packet.Has x 4157 19 (key b)

variable {x y : Row} {i : Value} {v : Word}

theorem Round.active (g : Round x i v y) :
    Active (view (run x 60489) 4176) (nextTape v y) i := by
  have h := Held.step (a:=front) (y:=block (nextTape v y)) (Station.Round.arrival g)
  change Held _ _ (apply front (entering i)) at h
  rw [front_cost,front_act] at h
  have s := (prepare (y:=nextTape v y) h).active
  have e : edge (frame (frame (view (run x 59241) 4752) 77) 18)=
      view (run x 60489) 4176 := by
    have u (r : Row) : edge r=frame r 1 := by
      funext j
      rw [edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at s

theorem Round.high (g : Round x i v y) : run x 60489 4175=first i := g.active.native

theorem Round.command (g : Round x i v y) : Command (run x 60489) (first i) := by
  intro j h
  have z := g.active.command j h
  change (key (first i)).testBit j=view (run x 60489) 4176 (-↑(19:Nat)+↑j) at z
  rw [z,view]
  congr 1
  omega

theorem changed_view (x : Row) (b : Bool) :
    replace (view (run x 60489) 4176) (-1) b=view (changed x b) 4176 := by
  funext j
  simp only [replace,view,changed,show (4176:Int)+j=4175 ↔ j= -1 by omega]

theorem Round.installed (g : Round x i v y) (b : Bool) :
    Routing.Op.LeftEq (view (changed x b) 4176) (batch (key b::trail) (nextTape v y)) := by
  rw [←changed_view]
  exact g.active.code b

theorem Round.natural (g : Round x i v y) : changed x (first i)=run x 60489 := by
  funext j
  rw [changed,replace,←g.high]
  split
  · rename_i h
    rw [h]
  rfl

theorem Round.forward (g : Round x i v y) (b : Bool) :
    Wait (run (changed x b) 1311) v y (action i b) := by
  have h := g.active.execute b
  rw [changed_view] at h
  have w := Held.step (a:=back) (y:=Toggle.gate (pending v y)) h
  rw [back_cost,back_act] at w
  have e (r : Row) : frame (frame (view r 4176) 6) 84=view (run r 1170) 3636 := by
    rw [←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rw [e] at w
  have a := Pin.enter (o:=first) (i:=rotate (action i b)) (y:=pending v y) w
  rwa [←run_add] at a

theorem Round.wait (g : Round x i v y) : Wait (run x 61800) v y i := by
  have h := g.forward (first i)
  rwa [g.natural,action_first,←run_add] at h

theorem Wait.last (g : Wait x v y i) :
    Pin (run x 1326) 2966 (branchTape v y) first (rotate (rotate i)) := by
  have h := Seven.advance (y:=branchTape v y) g (first (rotate i))
  rwa [Seven.hop,g.same] at h

theorem Wait.branch (g : Wait x v y i) : Seven.Branch (run x 2652) v y i := by
  let j := rotate (rotate i)
  have h : Seven.Released (replace (run x 1326) 2966 (first j)) 2966
      (branchTape v y) (rotate j) := g.last.taken (first j)
  have a := Seven.Released.send (k:=Seven.enableCode v) (y:=outputTape v y) h
    (Seven.enable_cost _) (enable v) _ (Seven.enable_act _ _)
  change Pin (run (replace (run x 1326) 2966 (first (rotate (rotate i)))) 1326) _
    _ _ (rotate (rotate (rotate i))) at a
  rwa [g.last.same,(Seven.rotated i).2.2,←run_add] at a

theorem Round.branch (g : Round x i v y) : Seven.Branch (run x 64452) v y i := by
  have h := g.wait.branch
  rwa [←run_add] at h

theorem Round.output (g : Round x i v y) :
    Seven.Trio (run x 65778) 1742 (Seven.close y) (Seven.update v i) := by
  have h := g.branch.output
  rwa [←run_add] at h

theorem Round.execute (g : Round x i v y) (b : Bool) :
    Packet (run (changed x b) 9048) y (Seven.update v (action i b)) := by
  have h := (g.forward b).branch.returns
  rwa [←run_add,←run_add] at h

end Rule30.HiddenTile.Holly.Home.Radix.Opcode

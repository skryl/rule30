import Rule30.DoubleTapePentRadixOpcodeRun

/-! A fixed rule table for each program. On the Holly source domain
the command issued at each scan matches the real current head. Its
high bit enables the append on a nonempty appendant. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode
open Queue (Fits input tape)
open Ivy.Fifo (Word line cursor)
open Hub (first second third)

def Loaded (x : Row) (p : CTS.Program) (w : Word) := Ready x (Ivy.Fifo.table p) 0 (input w)

variable {x : Row} {p : CTS.Program} {w : Word}

theorem cyclic (p : CTS.Program) : Station.Repeats (stream (Ivy.Fifo.table p)) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  rw [stream,stream,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem feed (p : CTS.Program) : Station.maps (stream (Ivy.Fifo.table p))=Queue.feed p := rfl

theorem installation (p : CTS.Program) : ∃e : Encoding,∀w,Loaded (e.row w) p w :=
  Station.periodic (cyclic p)

theorem Loaded.after (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    Ready (orbit x k) (Ivy.Fifo.table p) k (input (line p w k)) := by
  have h := Station.Ready.after g k
  rwa [Nat.zero_add,feed,Queue.stateAt a] at h

theorem Loaded.spatial (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Station.Ready.spatial g,feed]
  apply exists_congr
  intro k
  rw [Queue.stateAt a,(a k).empty]

theorem Loaded.vertical (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Station.Ready.vertical g,feed]
  apply exists_congr
  intro k
  rw [Queue.stateAt a,(a k).empty]

theorem Loaded.heartbeat (g : Loaded x p w) (a : Fits p w)
    (q : ∀k,line p w k≠[]) (t : Nat) :
    run x (t+period*p.size) sensor=run x t sensor := by
  apply Station.Ready.forever g (cyclic p) _ t
  intro k
  rw [feed,Queue.stateAt a,ne_eq,(a k).empty]
  exact q k

theorem Loaded.scan (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let y := orbit x k
    let h := (line p w k).head?.getD false
    Command (run y 60489) h ∧
    (run y 60489 4175,run y 61800 3578,run y 63126 2966)=Seven.Bits (line p w k) ∧
    run y 64452 2354=(h && !(Ivy.Fifo.table p k).isEmpty) ∧
    (run y 65778 1742,run y 67104 1130,run y 68430 518)=Seven.Bits (line p w (k+1)) := by
  have r := (g.after a k).round
  have e : first (input (line p w k))=(line p w k).head?.getD false := by
    rw [first,(a k).bits.1,Bool.not_not]
  have b := r.wait.value
  have c := r.wait.last.value
  have j := r.branch.value
  have d := r.output.pins
  rw [(Seven.rotated _).1] at b
  rw [←run_add,(Seven.rotated _).2.1] at c
  rw [Seven.Display,←run_add,←run_add,Seven.update,a k,←Ivy.Fifo.tick] at d
  rw [show (1742:Int)-612=1130 by decide,show (1742:Int)-1224=518 by decide] at d
  dsimp only
  rw [←e,r.high,b,c,j,d.1,d.2.1,d.2.2]
  refine ⟨r.command,?_,rfl,?_⟩
  · simp [Seven.Bits,first,second,third,(a k).bits.1,(a k).bits.2.1,(a k).bits.2.2]
  simp [Seven.Bits,first,second,third,(a (k+1)).bits.1,(a (k+1)).bits.2.1,(a (k+1)).bits.2.2]

theorem Loaded.commands (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let h := run x (period*k+65778) 1742
    let y := run x (period*(k+1)+60489)
    Routing.Op.LeftEq (Fir.view y 4176) (west (Ivy.Fifo.table p) (k+1) h) ∧
    Command y h := by
  dsimp only
  rw [Nat.mul_succ,Nat.add_assoc,run_add x (period*k),run_add x (period*k)]
  exact (g.after a k).issued

end Rule30.HiddenTile.Holly.Home.Radix.Opcode

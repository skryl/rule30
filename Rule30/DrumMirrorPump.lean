import Rule30.DrumMirrorDelay

/-! End-to-end statement in absolute coordinates. All three assignments
precede all three deliveries. No further edits occur on this orbit. -/
namespace Rule30.DrumMirror.Rail
open EdgeTrain (put)
open Recurrent (frame translate)
set_option Elab.async false
set_option maxHeartbeats 4000000

def shift (x : Row) (a : Int) : Row := fun i => x (i-a)

def install (n : Nat) (tail : Row) : Row :=
  shift (board n (shift tail 7)) (-7)

def afterWrites (x : Row) (w : Fin 8) : Row :=
  let a := put (run x 8) (-1) (w.val.testBit 0)
  let b := put (run a 39) (-19) (w.val.testBit 1)
  put (run b 39) (-37) (w.val.testBit 2)

def lag (n : Nat) := 10+8*n

theorem outside (n : Nat) (tail : Row) (i : Int)
    (far : i < -919-456*(n:Int) ∨ 196≤i) : install n tail i=tail i := by
  rw [install,shift,board,prepare,cells,if_neg (by omega),if_neg (by omega),shift]
  congr 1
  omega

theorem align (n : Nat) (tail : Row) :
    shift (install n tail) 7=board n (shift tail 7) := by
  funext i
  rw [shift,install,shift,show i-7- -7=i by omega]

theorem shifted (x : Row) (t : Nat) (a i : Int) :
    run (shift x a) t i=run x t (i-a) := translate x t a i

theorem passShift (x : Row) (a : Int) :
    move (shift x a) none=shift (run x 13) (a+6) := by
  funext i
  rw [move_none,frame,shifted,shift]
  congr 1
  omega

theorem writeShift (x : Row) (a : Int) (b : Bool) :
    move (shift x a) (some b)=shift (run (put (run x 8) (6-a) b) 5) (a+6) := by
  have e : change (run (shift x a) 8) (some b)=shift (put (run x 8) (6-a) b) a := by
    funext i
    rw [change,put,shifted,shift,put]
    split <;> split <;> first | rfl | omega
  funext i
  rw [move,e,shifted,shift]
  congr 1
  omega

theorem ports_eq (x : Row) (w : Fin 8) :
    go (shift x 7) (ports w)=shift (run (afterWrites x w) 5) 49 := by
  rw [ports,go,writeShift,go,passShift,go,passShift,
    go,writeShift,go,passShift,go,passShift,go,writeShift,go]
  rw [← run_add,← run_add,← run_add,← run_add,← run_add,← run_add]
  rfl

theorem register (n k : Nat) (within : k≤3*n) (tail : Row) (w : Fin 8) :
    Packet.Has (run (afterWrites (install n tail) w) (239+104*k))
      (-157-48*(k:Int)) 28 (memory w) := by
  intro j l
  have u := checkpoint n k within (shift tail 7) w j l
  rw [← align,ports_eq,frame,shifted,← run_add] at u
  refine u.trans ?_
  congr 1 <;> omega

theorem receive (n : Nat) (tail : Row) (w : Fin 8) (i : Fin 3) :
    run (afterWrites (install n tail) w) (39*(lag n+3*i.val)-86)
      (site (lag n+3*i.val))=w.val.testBit i.val := by
  have u := delivery n (shift tail 7) w i
  rw [← align,ports_eq,frame,shifted,← run_add] at u
  refine Eq.trans ?_ u
  unfold lag site
  congr 1 <;> omega

end Rule30.DrumMirror.Rail

import Rule30.TrackSpoolDuoCounter

/-! A program with a genuine choice. At zero the machine goes
directly to halt. Otherwise it decrements X once, then increments
it forever. All inputs with X bounded by a common Y have the same
physical ray and read date. This program is decidable. -/
namespace Rule30.TrackSpool.Duo.Example
open DoubleRelay.Bobbin Weave.Counter Machine
set_option Elab.async false
set_option maxHeartbeats 1300000

def program : Program (Fin 3) :=
  fun q => if q=0 then .decX 1 2 else if q=1 then .incX 1 else .halt
def start (x y : Nat) : Two.Config (Fin 3) := ⟨0,x,y⟩
def a := Small.symbols 3
def c := Small.machine program
def size (y : Nat) := Weave.Counter.width y.log2+1
def row (x y : Nat) := Duo.board a c 0 (startFrame (start x y))
def read (y : Nat) (r : Row) :=
  let t := time a c (size y) 2
  run r t (Duo.terminal a c 0 (size y)+↑t)

theorem live (x y : Nat) : ¬Two.stopped program (start x y) := by
  change Two.Instr.decX (1:Fin 3) 2≠.halt
  decide

theorem equalWidth {x y : Nat} (h : x≤y) :
    (startFrame (start x y)).length=size y := by
  have f (w : List (Small.Letter (Fin 3))) : (frame w).length=w.length+1 := by
    cases w <;> simp [frame,Track.mark]
  rw [startFrame,f,Small.input,List.length_map,compact,Weave.Counter.length,level]
  change Weave.Counter.width (max x y).log2+1=_
  rw [show max x y=y by omega]
  rfl

theorem measured {x y : Nat} (h : x≤y) :
    read y (row x y)=decide (x=0) := by
  rw [read,←equalWidth h]
  exact Machine.zero program (start x y) (live x y)

theorem source (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (start x y) ↔ x=0 := by
  constructor
  · rintro ⟨n,d⟩
    apply Classical.byContradiction
    intro b
    have f (x i : Nat) :
        ¬Two.stopped program (iterateSource (Two.step program) ⟨1,x,y⟩ i) := by
      induction i generalizing x with
      | zero => change Two.Instr.incX (1:Fin 3)≠.halt;decide
      | succ i ih => exact ih (x+1)
    cases n with
    | zero => exact live _ _ d
    | succ n =>
      rw [iterateSource,show Two.step program (start x y)=⟨1,x-1,y⟩ by
        change (if x=0 then Two.Config.mk (2:Fin 3) x y else ⟨1,x-1,y⟩)=_
        rw [if_neg b]] at d
      exact f _ _ d
  intro h
  subst x
  exact ⟨1,rfl⟩

theorem discrimination {x y : Nat} (h : x≤y) :
    read y (row x y)=true ↔ Halts (Two.step program) (Two.stopped program) (start x y) := by
  rw [measured h,decide_eq_true_eq,source]

end Rule30.TrackSpool.Duo.Example

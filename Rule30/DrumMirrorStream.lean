import Rule30.DrumMirrorEpisode

/-! Any finite list of triples and waits. In the controlled mode the
entire preparation depends only on waits. In the ordinary mode both
endpoints are literal cells on a single untouched Rule 30 orbit. -/
namespace Rule30.DrumMirror.Rail
open Recurrent (frame frame_add frame_zero translate)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def tape (plain : Bool) : List Request → List Nat
  | [] => []
  | r::rs => script plain r++tape plain rs

def elapsed : List Request → Nat
  | [] => 0
  | r::rs => blocks r+elapsed rs

def drive (x : Row) : List Request → Row
  | [] => x
  | r::rs => drive (advance x r) rs

def stream (plain : Bool) (rs : List Request) (tail : Row) :=
  shift (prepare (tape plain rs) 26 initial (shift tail 7)) (-7)

variable {p : Bool} {r : Request} {x : Row} {rs vs : List Request}

theorem length_tape (p : Bool) (rs : List Request) : (tape p rs).length=3*elapsed rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [tape,List.length_append,size,ih,elapsed,Nat.mul_add]

theorem finite (p : Bool) (rs : List Request) (tail : Row) (i : Int)
    (outside : i < -7-57*(elapsed rs:Int) ∨ 19≤i) : stream p rs tail i=tail i := by
  rw [stream,shift,prepare,length_tape,if_neg (by omega),if_neg (by omega),shift]
  congr 1
  omega

theorem loaded (p : Bool) (rs : List Request) (tail : Row) :
    Ready (shift (stream p rs tail) 7) (tape p rs) := by
  have s : shift (stream p rs tail) 7=prepare (tape p rs) 26 initial (shift tail 7) := by
    funext i
    rw [shift,stream,shift,show i-7- -7=i by omega]
  rw [s]
  exact prepared _ _ _ _

theorem common (a : rs.map Request.delay=vs.map Request.delay) (tail : Row) :
    stream false rs tail=stream false vs tail := by
  have e : tape false rs=tape false vs := by
    induction rs generalizing vs with
    | nil => cases vs <;> simp_all [tape]
    | cons r rs ih =>
      cases vs with
      | nil => simp at a
      | cons v vs =>
        simp only [List.map_cons,List.cons.injEq] at a
        rw [tape,tape,ih a.2,script,script,a.1]
        rfl
  rw [stream,stream,e]

theorem Ready.follow (h : Ready x (tape p (rs++vs))) :
    Ready (drive x rs) (tape p vs) := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rs ih =>
    rw [List.cons_append,tape] at h
    exact ih h.reset

theorem relativeRead (x : Row) (r : Request) (i : Fin 3) :
    read (shift x 7) r i=
      run (afterWrites x r.data) (39*(lag r.delay+3*i.val)-86) (site (lag r.delay+3*i.val)) := by
  rw [read,ports_eq,frame,shifted,← run_add]
  unfold lag site
  congr 1 <;> omega

theorem relativeNext (x : Row) (r : Request) :
    advance (shift x 7) r=
      shift (run (afterWrites x r.data) (39*blocks r-86)) (7+18*(blocks r:Int)) := by
  funext j
  rw [advance,ports_eq,frame,shifted,← run_add,shift]
  unfold blocks
  congr 1 <;> omega

theorem controls (rs vs : List Request) (r : Request) (tail : Row) (i : Fin 3) :
    read (drive (shift (stream false (rs++r::vs) tail) 7) rs) r i=r.data.val.testBit i.val := by
  have u := (loaded false (rs++r::vs) tail).follow (rs:=rs) (vs:=r::vs)
  rw [tape] at u
  exact u.deliver i

theorem Ready.plain (h : Ready x (tape true (rs++vs))) :
    Ready (frame x (3*elapsed rs)) (tape true vs) := by
  induction rs generalizing x with
  | nil => rw [elapsed,Nat.mul_zero,frame_zero];exact h
  | cons r rs ih =>
    rw [List.cons_append,tape] at h
    have e := ih h.reset
    rw [h.ordinary,← frame_add,← Nat.mul_add] at e
    exact e

theorem time (x : Row) (k t : Nat) (j : Int) :
    run (frame (shift x 7) (3*k)) t j=run x (39*k+t) (j-7-18*(k:Int)) := by
  unfold frame
  rw [translate,← run_add,shifted]
  congr 1 <;> omega

theorem autonomous (rs vs : List Request) (r : Request) (tail : Row) (i : Fin 3) :
    let y := stream true (rs++r::vs) tail
    let a := elapsed rs+i.val
    let b := elapsed rs+lag r.delay+3*i.val
    run y (39*a+8) (site a)=r.data.val.testBit i.val ∧
    run y (39*b) (site b)=r.data.val.testBit i.val := by
  have u := (loaded true (rs++r::vs) tail).plain (rs:=rs) (vs:=r::vs)
  rw [tape] at u
  have s := u.supplied i
  have a := u.arrival i
  rw [time] at s
  rw [← frame_add,← Nat.mul_add,frame,shifted] at a
  constructor
  · refine Eq.trans ?_ s
    unfold site
    congr 1 <;> omega
  refine Eq.trans ?_ a
  unfold site
  congr 1 <;> omega

end Rule30.DrumMirror.Rail

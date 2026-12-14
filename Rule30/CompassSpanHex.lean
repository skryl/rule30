import Rule30.CompassSpanProgram

/-!
The Ring reports both outputs directly from raw cells at each
launch. The only unbounded quantities carried to a new launch
are the elapsed time and the light-cone bound on support.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span.Hex
open Pulse (Word)
open Plan (Target)
open CTS (next initial halted)
open Ring (row code line)
open HeadPilot (q)

def inspect (d : Shuttle.Bank) (mark : Int) (B : Nat) (x : Row) : Report :=
  if x 2 then ⟨0,true,false⟩ else
    let W := width x B
    let j := position W 32/4
    let a := Timed.Hex.delay x j
    let y := q.after x a
    ⟨32*a+distance W y (Shuttle.choose d x),false,x mark⟩

def program (p : Target) := inspect (Shuttle.compile p) (line p.mark.val)

theorem align {j e : Nat} {b : Bool} {w v : Word}
    (a : Ring.Write (row (j+1) w) (Ring.table v) e) :
    distance (64*Ring.launch j (b::w)) (row (j+1) w) (Shuttle.table v)=32*e := by
  let B := 64*Ring.launch (j+1) w+2
  have h : covers (row (j+1) w) B :=
    fun _ l => (Beam.edge (Ring.launch (j+1) w)).2 _ (by unfold B at l; omega)
  have g := (equivalent h v e).mpr a
  rw [write,arrival (Race.ringGate (j+1) w),hexWidth h] at g
  rw [g]
  cases Shuttle.table v <;> simp only [distance,hex,List.length_cons]
  rw [show j+(w.length+1)=j+1+w.length by omega]

theorem report (p : Target) {j B : Nat} {b : Bool} {w : Word}
    (g : covers (row j (b::w)) B) :
    ∃ t, Ring.Event (Ring.compile p) (row j (b::w)) t ∧
      program p B (row j (b::w))=⟨32*t,false,row j (b::w) (line p.mark.val)⟩ := by
  let r := Ring.rules p
  let v := if b then r (j%3) else []
  obtain ⟨e,h,_⟩ := Ring.append (j+1) w v
  refine ⟨Ring.skip j b w+e,?_,?_⟩
  · refine ⟨j,_,e,Ring.pop ..,?_,rfl⟩
    rw [Ring.afterPop,Ring.compile,Ring.physical,Ring.selected]
    exact h
  rw [program,inspect,Ring.empty,List.isEmpty_cons,if_neg (by decide)]
  dsimp only
  rw [lowHex g,Nat.mul_div_cancel_left _ (by decide),Timed.Hex.elapsed,
    Ring.afterPop,Shuttle.compile,Shuttle.physical,Ring.selected,hexWidth g,
    align (b:=b) (j:=j) h,Nat.mul_add]

theorem correct (p : Target) (n : p.prog.size=3) :
    Correct p (Ring.State (p:=p)) (program p) := by
  intro c x B h g
  have u := (Ring.controls n h).2.2.2.2
  obtain ⟨j,a,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at a u g ⊢
    cases w with
    | nil =>
      have z : Ruler.frame (row j []) 0=row j [] := by
        funext i; simp [Ruler.frame,run]
      simp [program,inspect,Ring.empty,halted,Target.marked,next,z]
      exact ⟨j,a,rfl⟩
    | cons b w =>
      obtain ⟨t,f,l⟩ := report p g
      rw [l]
      have s : Ring.State (p:=p) ⟨i,b::w⟩ (row j (b::w)) := ⟨j,a,rfl⟩
      refine ⟨by simp [halted],u,fun _ => Nat.mul_pos (by decide) (Ring.progress f).1,?_⟩
      exact Ring.nextState n s f

theorem detects (p : Target) (n : p.prog.size=3) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ k, (output (program p) (2*(32*Ring.launch 0 w+1)) (code.row w) k).alarm=true :=
  marked (correct p n) (Ring.init p w) (ringStart w)

theorem stops (p : Target) (n : p.prog.size=3) (w : Word) :
    Halts next halted (initial p.prog w) ↔
      ∃ k, (output (program p) (2*(32*Ring.launch 0 w+1)) (code.row w) k).empty=true :=
  empty (correct p n) (Ring.init p w) (ringStart w)

end Rule30.Rotor.Front.Pair.Compass.Span.Hex

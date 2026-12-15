import Rule30.HiddenTileCedarPeriod

/-! Each generated launch supplies a new complete raw singleton
to precisely the same Queue reader. A control allows the result
to be inverted on the way to the following writer. -/
namespace Rule30.HiddenTile.Cedar
open Fir (view view_run)
open Rotor.Front.Pair.Compass.Queue
open Spruce (reader Window delay child)
open Birch (Reads)
open Ruler (frame)

def pose (k : Nat) : Int := -8688*↑k-8689
def startTime (k : Nat) := elapsed k+8635
def stage (x : Row) (k : Nat) := view (run x (startTime k)) (pose k)
def tape (x : Row) (k : Nat) := view (stage x k) 709
def result (y : Row) := run y 98 122
def occupied (y : Row) :=
  ∃t,reader.RawMove [1,0] (frame y 0) t ∧ reader.Mark 2 1 (frame y (2*t))

variable {x y : Row} {s b : Bool} {f : Feed} {n k : Nat}

theorem Aligned.ready (g : Aligned x f n s) (k : Nat) :
    Ready (stage x k) (evolve f n s (k+1))
      (view (view (supply f (n+k+1)) 8688) (0-8689)) := by
  have h := (g.after k).entry.ready
  rw [orbit,view_run,←run_add] at h
  have e : view (view (run x (elapsed k+8635)) (-8688*↑k)) (0-8689)=stage x k := by
    funext i
    rw [stage,view,view,view,startTime]
    congr 1;unfold pose;omega
  rw [e] at h
  exact h

theorem Aligned.tape (g : Aligned x f n s) (k : Nat) :
    Window (tape x k) (evolve f n s (k+1)) := (g.ready k).window

theorem transcript (h : Window y s) (t : Nat) :
    Reads reader y 0 0 [s] ∧
    (reader.RawMove [1,0] (frame y 0) t ↔ t=Spruce.delay s) ∧
    Reads reader y (Spruce.delay s) 3 (child s) ∧
    ¬reader.Mark 2 1 (frame y 0) ∧
    (reader.Mark 2 1 (frame y (2*Spruce.delay s)) ↔ s=true) ∧
    (occupied y ↔ s=true) :=
  ⟨h.writer,h.duration t,h.child,h.moves.1,h.moves.2.2,h.decides.trans (Spruce.source _)⟩

theorem parsed (h : Window y s) (b : Bool) :
    reader.parse y 0 [b]=true ↔ b=s := by
  have p := h.writer.1
  rw [show (2*0:Nat)=0 by decide,Ruler.origin] at p
  constructor
  · intro z
    exact (List.cons.inj (Flare.Late.unique z p).2).1
  rintro rfl
  exact p

theorem Aligned.transfers (g : Aligned x f n s) (k : Nat) :
    let y := Cedar.tape x k
    let z := Cedar.tape x (k+1)
    (occupied y ↔ result y=true) ∧
    (∀b,reader.parse z 0 [b]=true ↔ b=(result y ^^ f (n+k+1))) ∧
    z 29=(result y ^^ f (n+k+1)) := by
  dsimp only
  have a := g.tape k
  have u := g.tape (k+1)
  rw [result,a.lastBit,show n+k+1=n+(k+1) by omega]
  exact ⟨(transcript a 0).2.2.2.2.2,parsed u,u.firstBit⟩

theorem positions (x : Row) (k : Nat) :
    tape x k 29=run x (elapsed k+8635) (-8688*↑k-7951) ∧
    result (tape x k)=run x (elapsed k+8733) (-8688*↑k-7858) := by
  constructor
  · rw [tape,stage,startTime,view,view]
    congr 1;unfold pose;omega
  rw [result,tape,stage,view_run,view_run,←run_add,startTime,view,view,
    show elapsed k+8635+98=elapsed k+8733 by omega]
  congr 1;unfold pose;omega

def hold : Feed := fun _ => false
def toggle : Feed := fun _ => true

theorem stay (n k : Nat) (s : Bool) : evolve hold n s k=s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve,ih,hold,Bool.xor_false]

theorem phase (s : Bool) (n k : Nat) :
    evolve toggle n s k=(s ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    rw [evolve,ih,toggle]
    by_cases h : k%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)]
      cases s <;> rfl
    rw [decide_eq_false h,decide_eq_true (by omega)]
    cases s <;> rfl

theorem Aligned.holds (g : Aligned x hold n s) (k : Nat) : Window (Cedar.tape x k) s := by
  have q := g.tape k
  rwa [stay] at q

theorem Aligned.copy (g : Aligned x hold n s) (k : Nat) :
    (∀i : Nat,i<232 → Cedar.tape x (k+1) i=Cedar.tape x k i) ∧
    (occupied (Cedar.tape x k) ↔ reader.parse (Cedar.tape x (k+1)) 0 [true]=true) ∧
    result (Cedar.tape x k)=Cedar.tape x (k+1) 29 := by
  have a := g.holds k
  have b := g.holds (k+1)
  refine ⟨?_,?_,a.lastBit.trans b.firstBit.symm⟩
  · intro i l
    simpa only [Int.zero_add] using (b i l).trans (a i l).symm
  rw [(transcript a 0).2.2.2.2.2,parsed b]
  exact eq_comm

end Rule30.HiddenTile.Cedar

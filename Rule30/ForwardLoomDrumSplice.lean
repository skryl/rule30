import Rule30.ForwardLoomDrumCue

/-! A diagnostic run with a single changed cell. All rows before
the edit are the original rows. All later rows use ordinary Rule 30. -/
namespace Rule30.ForwardLoom.Drum.Relay
open Weave Weave.Block HiddenTile
open Ruler (frame)
open Source (Tape line)

def edit (u v : Tape) := flip (frame (line true (u++v)) (cue u v)) (ray u v)
def movie (u v : Tape) (t : Nat) : Row :=
  if t<cue u v then run (line true (u++v)) t
  else run (flip (run (line true (u++v)) (cue u v)) (site u v)) (t-cue u v)
def elapsed (v : Tape) := 954+time (suffix v) false

variable {u v : Tape} {t : Nat}

theorem one_edit (u v : Tape) :
    let c := cue u v
    let j := site u v
    let x := line true (u++v)
    (∀ t, t<c → movie u v t=run x t) ∧ run x c j=false ∧ movie u v c j=true ∧
    (∀ i, i≠j → movie u v c i=run x c i) ∧
    (∀ t, c≤t → movie u v (t+1)=Rule30.step (movie u v t)) := by
  dsimp only
  have a := (first_bit u v).1
  refine ⟨fun t h => by rw [movie,if_pos h],a,?_,?_,?_⟩
  · simp [movie,run,flip,a]
  · intro i h
    simp [movie,run,flip,h]
  intro t h
  rw [movie,movie,if_neg (by omega),if_neg (by omega),
    show t+1-cue u v=t-cue u v+1 by omega,run]

private theorem translate (x : Row) (j : Int) (c t : Nat) (i : Int) :
    run (flip (run x c) (j+↑c)) t i=run (flip (frame x c) j) t (i-↑c) := by
  induction t generalizing i with
  | zero =>
    simp only [run,flip,Ruler.frame,show i-↑c+↑c=i by omega]
    simp only [show i-↑c=j ↔ i=j+↑c by omega]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-↑c=i-↑c-1 by omega,show i+1-↑c=i-↑c+1 by omega]

theorem frame_eq (h : cue u v≤t) (i : Int) :
    movie u v t i=frame (edit u v) (t-cue u v) (i-↑t) := by
  rw [movie,if_neg (by omega),site,translate,Ruler.frame,
    show i-↑t+↑(t-cue u v)=i-↑(cue u v) by omega]
  rfl

theorem time_eq (u v : Tape) :
    cue u v+elapsed v=stage true (target u v) := by
  rw [elapsed,←Nat.add_assoc,(dates u v).2.1]

theorem stock_ready (u v : Tape) {r : Nat} (e : r≤elapsed v) :
    Low (frame (edit u v) r) (gate (u++v).length)
      (13+offset (track (u++v))+(cue u v+r)) := by
  have h := Source.installed (!true) true (u++v)
  have c := (dates u v).1
  have a : Low (frame (line true (u++v)) (cue u v)) (gate (u++v).length)
      (13+offset (track (u++v))+cue u v) :=
    h.low.wait (fun t ht => Mounted.before (b:=true) h (by omega))
  rw [←Nat.add_assoc]
  apply (low_flip a (k:=ray u v) (by unfold ray;omega)).wait
  intro i hi
  have f := before (active u v) (r:=i) (by unfold elapsed at e;omega)
  have z := (dates u v).2.2
  rw [show ray u v-1242-↑(width (suffix v))=gate (u++v).length by unfold ray;omega,
    pair,show (34+offset (suffix v)+i)%34=(13+offset (track (u++v))+cue u v+i)%34
    by omega] at f
  exact f

theorem falls (u v : Tape) :
    Fall (frame (edit u v) (elapsed v)) (gate (u++v).length) := by
  have z := arrived (active u v)
  rw [show ray u v-1242-↑(width (suffix v))=gate (u++v).length by unfold ray;omega,
    (parts v).2.2.1] at z
  have p := (dates u v).2.2
  have e := phase_time (suffix v) false
  rw [(parts v).2.2.1,show phase false=2 by rfl] at e
  exact ⟨(stock_ready u v (Nat.le_refl _)).adjust (by unfold elapsed;omega),z⟩

theorem early (e : t≤stage true (target u v)) (i : Int) (l : i≤20) :
    movie u v t i=clock t i := by
  by_cases f : t<cue u v
  · have q := (dates u v).1
    rw [movie,if_pos f]
    exact (Source.installed false true (u++v)).unchanged (Or.inr (by omega)) l
  have d := time_eq u v
  have g := stock_ready u v (r:=t-cue u v) (by omega) (i-↑t) (by unfold gate;omega)
  rw [show cue u v+(t-cue u v)=t by omega,stock_at] at g
  rw [frame_eq (by omega)]
  exact g

theorem late (e : stage true (target u v)≤t) (i : Int) :
    movie u v t i=frame (frame (edit u v) (elapsed v)) (t-stage true (target u v)) (i-↑t) := by
  have d := time_eq u v
  rw [frame_eq (by omega),←Ruler.add,
    show elapsed v+(t-stage true (target u v))=t-cue u v by omega]

end Rule30.ForwardLoom.Drum.Relay

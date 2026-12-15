import Rule30.TwoColumnSheetSharp

/-!
An executable instruction-independent layout for the free gate.
The compiler traverses the frontier once. Every command and every
admitted pair use the same jobs and the same stage boundaries.
-/
namespace Rule30.Two.Column.Path.Six.Gate
open Reach
open First (atStep)
open Ray (Table State Label)
variable {p : Table 5} {x y n h : Nat} {s : State 5}


open Sheet (stack clock)

abbrev Frames := List (List (Paths.Path 5))

def layout (b : Nat) := Sheet.compile transfer free 0 b (limit b)

def fill (frames : Frames) (p : Table 5) (x y h : Nat) :=
  (frames[h]?.getD []).map (trial p ⟨0,x,y⟩)

def text (u : List Trial) := bits (wire (fun i => u[i]?.getD idle)) (13*u.length)

def generate (frames : Frames) (p : Table 5) (x y : Nat) :=
  text (stack (fill frames p x y) frames.length)

def install (p : Table 5) (x y b : Nat) := Stream.encode.row (generate (layout b) p x y)

def dateAt (b h : Nat) := clock (fill (layout b) transfer 0 0) h

variable {b : Nat}

theorem equal (v : Fixed p) (x y : Nat) (l : h<limit b) :
    fill (layout b) p x y h=Sheet.deck p free ⟨0,x,y⟩ b h := by
  rw [fill,layout,Sheet.entry _ _ _ _ _ _ l,Sheet.deck,shape v]
  rfl

theorem prepared (v : Fixed p) (a : x<b) (c : y<b) :
    Sheet.matchesAt p ⟨0,x,y⟩ (fill (layout b) p x y) (limit b) := by
  intro h
  by_cases l : h<limit b
  · rw [equal v _ _ l]
    exact Sheet.solve (s:=⟨0,x,y⟩) ⟨a,c⟩ (fun _ u => maximum v a c u) free h
  exact ⟨fun f => False.elim (l f.1),fun f => False.elim (l (maximum v a c f))⟩

theorem loaded (p : Table 5) (x y b : Nat) :
    install p x y b=Sheet.row (fill (layout b) p x y) (limit b) := by
  rw [install,generate,show (layout b).length=limit b from Sheet.size _ _ _ _ _]
  rfl

theorem schedule (p : Table 5) (x y b h : Nat) :
    clock (fill (layout b) p x y) h=dateAt b h := by
  unfold dateAt clock
  induction h with
  | zero => rfl
  | succ h ih => rw [Sheet.length,Sheet.length];simp [fill] at ih ⊢;omega

theorem launch (v : Fixed p) (a : x<b) (c : y<b) :
    (Sheet.simulation p).Rel ⟨0,x,y⟩ (install p x y b) := by
  rw [loaded];exact Sheet.launch (prepared v a c)

theorem correct (v : Fixed p) (a : x<b) (c : y<b) :
    Halts (step p) (stopped p) ⟨0,x,y⟩ ↔ detector.eventually (install p x y b) :=
  (Sheet.simulation p).correct (launch v a c)

theorem report (v : Fixed p) (a : x<b) (c : y<b) (h : Nat) :
    (∃ t, dateAt b h≤t ∧ t<dateAt b (h+1) ∧ detector.fires (run (install p x y b) t)) ↔
    atStep p ⟨0,x,y⟩ h := by
  rw [loaded,←schedule p x y b h,←schedule p x y b (h+1)]
  exact Sheet.stage (prepared v a c) h

theorem silent (p : Table 5) (x y b t : Nat) (v : dateAt b (limit b)≤t) :
    ¬detector.fires (run (install p x y b) t) := by
  rw [loaded]
  apply Sheet.silent
  rw [schedule];exact v

end Rule30.Two.Column.Path.Six.Gate

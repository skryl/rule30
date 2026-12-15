import Rule30.HiddenTileCurtainLoad

/-!
A single detector and a single pair of periodic tails for lists
of strict comparisons. No size restriction or separate entry
certificate is needed on any of the words.
-/
namespace Rule30.HiddenTile.Curtain
open Restart (Bits Matches gap stripe base Past)

structure Query where
  word : Bits
  threshold : Nat

def Query.reports (a : Query) := a.word.count true<a.threshold
def width : List Query → Nat
  | [] => 6
  | a::_ => size a.word.length

def chain : List Query → Row
  | [] => stripe
  | a::rs => plant a.threshold a.word (width rs) (chain rs)

def duration : List Query → Nat
  | [] => 0
  | a::rs => time a.threshold a.word.length+gap (width rs)+duration rs

def done : List Query → Prop
  | [] => False
  | a::_ => a.reports

def State (rs : List Query) (x : Row) := Matches x (chain rs) (width rs)

theorem validChain : ∀ rs : List Query, Quiet (chain rs) (width rs)
  | [] => by
    intro x _ _ bad
    obtain ⟨t,l,r,_,_⟩ := bad
    rw [width] at l r
    unfold Restart.edge at r
    omega
  | a::rs => quiet a.threshold a.word (width rs) (chain rs)

theorem ready {x : Row} {a : Query} {rs : List Query} (s : State (a::rs) x) :
    Ready x a.threshold a.word (width rs) (chain rs) := s

theorem idle {x : Row} (h : State [] x) (u : Nat) : State [] (run x u) := by
  have f : ∀ i : Int, i≤ -6 → run x 0 i=decide (i%2=0) :=
    fun i hi => h i (by rw [width];omega)
  intro i hi
  rw [width] at hi
  have g := Difference.persistent (a:= -6) (by decide) f u i (by omega)
  rwa [Nat.zero_add] at g

theorem blank {x : Row} (s : State [] x) (u : Nat) : ¬detector.fires (run x u) := by
  intro bad
  have a := narrow bad 0 (by decide)
  rw [Ruler.frame,show (-12:Int)-↑u+↑(0:Nat)+↑u= -12 by omega,idle s u _ (by rw [width];decide)] at a
  exact Bool.false_ne_true a.symm

def machine : Simulation List.tail done detector where
  Rel := State
  finish := by
    intro rs x s d
    cases rs with
    | nil => exact d.elim
    | cons a rs => exact ⟨_,(ready s).high.hit d⟩
  advance := by
    intro rs x s d
    cases rs with
    | nil => exact ⟨1,by decide,idle s 1,fun i _ => blank s i⟩
    | cons a rs =>
      have h : a.threshold≤a.word.count true := Nat.le_of_not_lt d
      exact ⟨_,by unfold time budget;omega,(ready s).restart h,
        fun _ ht => (ready s).hold h (validChain rs) ht⟩

theorem source (rs : List Query) : Halts List.tail done rs ↔ ∃ a∈rs, a.reports := by
  induction rs with
  | nil =>
    have g (n : Nat) : iterateSource List.tail ([] : List Query) n=[] := by
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    simp [Halts,g,done]
  | cons a rs ih =>
    rw [show Halts List.tail done (a::rs) ↔ a.reports ∨ Halts List.tail done rs by
      constructor
      · rintro ⟨_ | n,h⟩
        · exact .inl h
        exact .inr ⟨n,h⟩
      rintro (h|⟨n,h⟩)
      · exact ⟨0,h⟩
      exact ⟨n+1,h⟩,ih]
    simp

theorem west (rs : List Query) : Past (chain rs) (base (duration rs)) := by
  induction rs with
  | nil => exact fun _ _ => rfl
  | cons a rs ih =>
    have t := ih.underneath (j:=top (width rs)) (by unfold base top;omega)
      (Restart.pause (width rs)) (gap (width rs))
    have g : Past (model (width rs) (chain rs)) (base (duration rs)-4*↑(gap (width rs))) := by
      intro i hi
      rw [model,if_pos (by unfold base Restart.edge at *;omega)]
      exact t i hi
    have f := g.underneath (j:=0) (by unfold base;omega)
      clockPair (time a.threshold a.word.length)
    intro i hi
    rw [duration] at hi
    rw [chain,plant,if_pos (by unfold base port at *;omega)]
    exact f i (by unfold base at *;omega)

def code (jobs : Bits → List Query) :=
  Restart.install (fun w => duration (jobs w)) (fun w => top (width (jobs w)))
    (fun w => chain (jobs w))

theorem initial (jobs : Bits → List Query) (w : Bits) :
    machine.Rel (jobs w) ((code jobs).row w) :=
  Restart.installed (size:=fun w => duration (jobs w)) (endAt:=fun w => top (width (jobs w)))
    (row:=fun w => chain (jobs w)) (w:=w) (west (jobs w))

theorem correct (jobs : Bits → List Query) (w : Bits) :
    detector.eventually ((code jobs).row w) ↔ ∃ a∈jobs w, a.reports :=
  (machine.correct (initial jobs w)).symm.trans (source _)

end Rule30.HiddenTile.Curtain

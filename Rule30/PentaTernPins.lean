import Rule30.PentaTernSource

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

/-- A fixed contact is blank or names one positive line.
There are no values computed by the wiring. -/
def sample (v : Bundle α) (m : Option α) := m.elim false v

def pack (a : α) := List.replicate 5 (some a)
def change (a : α) : List (Option α) := [none,some a,none,some a,some a]
def holes (n : Nat) : List (Option α) := List.replicate n none

variable [DecidableEq α]

def diagram (L : List α) (p : Probe α) :=
  let v := (choose L p.allow).flatMap pack
  holes (front p.state).length ++ v ++ (holes 5 ++ (v ++ holes (back p.state).length))

def panel (L : List α) (g : Bank α) := L.flatMap (fun a => diagram L (g a))

def pins (p : Program Q) (S : List (Label Q)) :=
  diagram S (judge p) ++ (panel S (probe p 0) ++ (panel S (probe p 1) ++
    (panel S (probe p 2) ++ (choose S (turn p)).flatMap change)))

omit [DecidableEq α] in
theorem spread (L : List α) (w : Bundle α) :
    (L.flatMap pack).map (sample w)=L.flatMap (fun a => call (w a)) ∧
    (L.flatMap change).map (sample w)=L.flatMap (fun a => swap (w a)) := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,ih.1,ih.2]
    exact ⟨rfl,rfl⟩


theorem draw (L : List α) (p : Probe α) (w : Bundle α) :
    (diagram L p).map (sample w)=code L p w := by
  obtain ⟨r,a⟩ := p
  simp only [diagram,List.map_append,(spread _ w).1,code,prefixBits,line]
  cases r <;> rfl

theorem face (L : List α) (g : Bank α) (w : Bundle α) :
    (panel L g).map (sample w)=bank L g L w := by
  have e (K : List α) : (K.flatMap (fun a => diagram L (g a))).map (sample w)=bank L g K w := by
    induction K with
    | nil => rfl
    | cons a K ih =>
      rw [List.flatMap_cons,List.map_append,draw,ih];rfl
  exact e L

theorem wiring (p : Program Q) (S : List (Label Q)) (w : Signals Q) :
    (pins p S).map (sample w)=script p S w := by
  simp only [pins,List.map_append,draw,face,(spread _ w).2,script,line]

theorem size (p : Program Q) (S : List (Label Q)) :
    (pins p S).length=ticks p S := by
  rw [←List.length_map (f:=sample (fun _ => false)),wiring,cadence]


end Rule30.Penta.Tern

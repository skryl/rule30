import Rule30.TwoFeedbackControlGuard

/-!
The same detector at fixed sites works for every command sequence
whose final level is even. A six-slot predicate with low output false
always meets this condition. Both the legal orbit and a single change
to the zero wire at an arbitrary return have an exact alarm time.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line Wall

def distance (w : Word) (d : Nat) := 42*w.length+d
def board (r : Row) (w : Word) (d : Nat) := place r (distance w d)
def location (w : Word) (d : Nat) : Int := 6*↑(distance w d)+72

structure Live (r : Row) (w : Word) (l : Level) (d : Nat) : Prop where
  ready : Holds r w (Line.clock d stripe) l
  space : Clear w d

variable {r : Row} {u v w : Word} {q : Letter} {d : Nat} {l : Level}

private theorem terminal (a : At r (Line.clock d stripe) (phase l)) (p : d%8=7)
    (k : low l=false) (t : Nat) :
    detector.fires (run (place r d) t) ↔ t=13*d+4 ∧ l=0 := by
  by_cases e : t<13*d
  · exact iff_of_false (aligned a.base e) (by omega)
  have g : run (place r d) (13*d)=frame r d := by
    funext i
    unfold place frame
    rw [translate]
  have v := a.skip
  have u : Recurrent.advance (phase l) d=packet (decide (l≠0)) := by
    apply Fin.ext
    have j : ∀ l : Level, low l=false → l=0 ∨ l=2 := by decide
    rcases j l k with rfl|rfl
    · change (7+d)%8=6
      omega
    change (3+d)%8=2
    omega
  rw [u] at v
  rw [show t=13*d+(t-13*d) by omega,run_add,g,exact_time v]
  exact and_congr (by omega) (by simp)

theorem Live.visit (a : Live r (u++w) l d) :
    Live (frame r (42*u.length)) w (eval u l) d ∧
    run (board r (u++w) d) (546*u.length)=board (frame r (42*u.length)) w d := by
  refine ⟨⟨a.ready.execute,a.space.suffix⟩,?_⟩
  funext i
  unfold board place frame distance
  rw [translate,List.length_append]
  congr 1 <;> omega

theorem Live.alarm (a : Live r w l d) (k : low (eval w l)=false) (t : Nat) :
    detector.fires (run (board r w d) t) ↔ t=13*distance w d+4 ∧ eval w l=0 := by
  by_cases e : t<546*w.length
  · have p := a.space.guarded (by omega)
    exact iff_of_false (p.silent a.ready.base (by omega)) (by unfold distance;omega)
  have z : Live r (w++[]) l d := by simpa
  have h := z.visit
  rw [List.append_nil] at h
  rw [show t=546*w.length+(t-546*w.length) by omega,run_add,h.2]
  rw [board,show distance [] d=d by simp [distance]]
  rw [terminal h.1.ready a.space.phase k]
  exact and_congr (by unfold distance;omega) Iff.rfl

theorem Live.eventually (a : Live r w l d) (k : low (eval w l)=false) :
    detector.eventually (board r w d) ↔ eval w l=0 := by
  simp only [Detector.eventually,a.alarm k,exists_eq_left]

private theorem alter (r : Row) (w : Word) (d : Nat) :
    toggle (run (board r w d) 1) (location w d)=board (branch r true) w d := by
  funext i
  unfold board place branch location
  rw [if_pos rfl,toggle,toggle,translate]
  by_cases l : i=6*↑(distance w d)+72
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

theorem Live.edited (a : Live r w l d) (p : 0<w.length)
    (k : low (eval w (l+2))=false) (t : Nat) :
    detector.fires (run (toggle (run (board r w d) 1) (location w d)) t) ↔
      t+1=13*distance w d+4 ∧ eval w (l+2)=0 := by
  rw [alter]
  by_cases e : t+1<546*w.length
  · refine iff_of_false ((a.space.guarded p).edited a.ready.base (m:=1) (by omega) ?_) ?_
    · intro i h
      exact if_neg (by omega : i≠72)
    unfold distance
    omega
  have z : Holds r (w++[]) (Line.clock d stripe) l := by rw [List.append_nil];exact a.ready
  have g : At (during r true w.length) (Line.clock d stripe) (phase (eval w (l+2))) :=
    z.changed p true
  have h : run (board (branch r true) w d) (546*w.length-1)=place (during r true w.length) d := by
    funext i
    unfold board place distance
    rw [translate,physical _ _ p]
    congr 1
    omega
  rw [show t=546*w.length-1+(t+1-546*w.length) by omega,run_add,h,terminal g a.space.phase k]
  exact and_congr (by unfold distance;omega) Iff.rfl

def interrupt (x : Row) (u v : Word) (d : Nat) :=
  toggle (run x (546*u.length+1)) (location v d)

theorem Live.any_pass (a : Live r (u++v) l d) (p : 0<v.length)
    (k : low (eval v (eval u l+2))=false) :
    run (board r (u++v) d) (546*u.length+1) (location v d)=decide (eval u l=0) ∧
    (detector.eventually (interrupt (board r (u++v) d) u v d) ↔ eval v (eval u l+2)=0) := by
  obtain ⟨s,h⟩ := a.visit
  unfold interrupt
  rw [run_add,h]
  constructor
  · unfold board place location
    rw [translate,show 6*↑(distance v d)+72-6*↑(distance v d)=(72:Int) by omega]
    exact s.ready.read.2.2
  rw [Detector.eventually]
  simp only [s.edited p k]
  exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨13*distance v d+3,rfl,e⟩⟩

end Rule30.Two.Feedback.Control

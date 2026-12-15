import Rule30.CompassBellApertureSevenTwistSource

namespace Rule30.Watched.Control.Seven.Edge.Twist

theorem joint (cs : List Command) (g : Command) :
    let s := (install cs.length g).row (bits cs)
    let c := source cs g
    let y := next g (final cs false)
    Result s y (startTime cs+6) ∧
    Trace (rest cs.length) cs false (run s 56) ∧
    Anchor.Driven c c.tape.length cs false ∧
    (Anchor.reports c ↔ y=true) ∧ (y=false → Anchor.alive c) := by
  rw [wired]
  have h := supported cs g
  have a := answer cs g
  have v := installed cs g
  have b : remaining (rest cs.length) cs≤blocks cs.length+4 := by
    unfold remaining blocks;omega
  refine ⟨a,v,Anchor.traced h v b (quiet cs g),
    (Anchor.exact h).symm.trans (Anchor.answer a),?_⟩
  intro e
  rw [e] at a
  exact Anchor.running h a

theorem append (xs ys : List Command) (b : Bool) :
    final (xs++ys) b=final ys (final xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => exact ih (next a b)

def toggle (b : Bool) : Command := (b,!b)
def parity (w : List Bool) := w.foldl (· ^^ ·) false

theorem folded (w : List Bool) (b : Bool) :
    final (w.map toggle) b=w.foldl (· ^^ ·) b := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    have z : next (toggle a) b=(b ^^ a) := by cases a <;> cases b <;> decide
    rw [List.map_cons,final,z,ih,List.foldl_cons]

theorem odd (w : List Bool) :
    let cs := w.map toggle
    let s := (install w.length (false,true)).row (bits cs)
    let c := source cs (false,true)
    Result s (parity w) (startTime cs+6) ∧
      (Anchor.reports c ↔ parity w=true) ∧ (parity w=false → Anchor.alive c) := by
  have h := joint (w.map toggle) (false,true)
  dsimp only at h
  have v : next (false,true) (final (w.map toggle) false)=parity w := by
    rw [folded]
    unfold parity
    cases w.foldl (· ^^ ·) false <;> rfl
  rw [List.length_map,v] at h
  exact ⟨h.1,h.2.2.2⟩

theorem reused (w : List Bool) (a : Bool) :
    let cs := (a,a)::w.map toggle
    (alarm.eventually ((install cs.length (false,true)).row (bits cs)) ↔
      w.foldl (· ^^ ·) a=true) := by
  have h := (joint ((a,a)::w.map toggle) (false,true)).1
  have e : next (a,a) false=a := rfl
  rw [final,e,folded] at h
  have v : next (false,true) (w.foldl (· ^^ ·) a)=w.foldl (· ^^ ·) a := by
    cases w.foldl (· ^^ ·) a <;> rfl
  rw [v] at h
  exact Anchor.answer h

end Rule30.Watched.Control.Seven.Edge.Twist

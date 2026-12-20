import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadGate

/-! Phase and continuation laws for an arbitrary list of gate slots. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Commands (Op)
set_option maxRecDepth 6500
set_option maxHeartbeats 3700000

abbrev Program := List Gate
def controls : Program → Stream → Stream
  | [],p => p
  | a::s,p => drive a (controls s p)
def runGates : Program → Reg → Reg
  | [],r => r
  | a::s,r => runGates s (apply a r)
def Shows (x : Row) (t : Nat) (j : Int) (s : Program) (r : Reg) :=
  ∀u v,s=u++v → read x (t+84*u.length) (j+36*↑u.length)=runGates u r
structure Shape (f : Stream → Stream) (n d : Nat) : Prop where
  stride : d≤n
  timing : ∀p,skip n (f p)=lower d p
  seed : ∀{m p q},Same m p q → Same (n-d+m) (f p) (f q)

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {s : Program}

theorem Slot.program (g : Slot x t j (controls s p) r) :
    Slot x (t+84*s.length) (j+36*↑s.length) p (runGates s r) := by
  induction s generalizing t j r with
  | nil => simpa [controls,runGates] using g
  | cons a s ih =>
    rw [List.length_cons,runGates,
      show t+84*(s.length+1)=t+84+84*s.length by omega,
      show j+36*↑(s.length+1:Nat)=j+36+36*↑s.length by omega]
    exact ih g.gate

theorem join (u v : Program) (p : Stream) :
    controls (u++v) p=controls u (controls v p) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,controls,controls,ih]

theorem Slot.shows (g : Slot x t j (controls s p) r) : Shows x t j s r := by
  intro u v e
  rw [e,join] at g
  exact g.program.readout

theorem Shape.compose {f g : Stream → Stream} {n d k l : Nat}
    (a : Shape f n d) (b : Shape g k l) :
    Shape (fun p=>f (g p)) (n+k) (d+l) := by
  have c := a.stride
  have e := b.stride
  refine ⟨by omega,?_,?_⟩
  · intro p
    rw [skip_add,a.timing,skip_lower,b.timing,←lower_add,Nat.add_comm d l]
  intro m p q h
  rw [show n+k-(d+l)+m=n-d+(k-l+m) by omega]
  exact a.seed (b.seed h)

theorem shapeLane (w : List Op) (a : 3≤w.length) : Shape (lane w) w.length 3 := by
  refine ⟨a,fun p=>?_,?_⟩
  · rw [lane,skip_lower,skip_cat]
  intro m p q h
  exact (h.cat w).lower (k:=3) (by omega)

theorem shapeInput (a : Cmd) : Shape (input a) 14 3 := by
  have h := shapeLane (pulses a) (by rw [length];omega)
  rw [length] at h
  exact h

theorem shapeRoute (k : Nat) : Shape (route k) 28 6 := by
  unfold route
  by_cases g : k<64
  · simp only [if_pos g]
    exact (shapeInput _).compose (shapeInput _)
  simp only [if_neg g]
  let d := decide (k=64)
  have h := (shapeLane (launch d) (by cases d <;> decide)).compose
    (shapeLane (land d) (by cases d <;> decide))
  rw [duration] at h
  exact h

theorem shapeDrive (a : Gate) : Shape (drive a) 84 18 :=
  (shapeRoute (compile a).1).compose
    ((shapeRoute (compile a).2.1).compose (shapeRoute (compile a).2.2))

theorem shape (s : Program) : Shape (controls s) (84*s.length) (18*s.length) := by
  induction s with
  | nil =>
    refine ⟨by simp,?_,?_⟩
    · intro p;funext i;simp [skip,controls,lower]
    intro m p q h
    simpa [controls]
  | cons a s ih =>
    rw [List.length_cons,show 84*(s.length+1)=84+84*s.length by omega,
      show 18*(s.length+1)=18+18*s.length by omega]
    exact (shapeDrive a).compose ih

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad

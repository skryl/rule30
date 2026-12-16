import Rule30.ForwardLoomCycleLiveTag

/-! One-cell corruption inside the generated packet can remove
a compulsory beat on the next round. The test acts on a copy. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam Watched
open Watched.Control (Rail build)

def clear : Word → Nat → Bool
  | [],_ => true
  | c::w,x => (c || !x.testBit 0) && clear w (tick c x)

def delivers (w : Word) (i x : Nat) :=
  let y := Recall.toggle x i
  clear w y && decide (tag (Watched.Control.Store.feed w y)=[true,false,true,true])

theorem carry {w : Word} {x y : Nat} (g : clear w y=true) (m : Match x y (4+w.length)) :
    Recall.Clean w x ∧ Match (Watched.Control.Store.feed w x) (Watched.Control.Store.feed w y) 4 := by
  induction w generalizing x y with
  | nil => exact ⟨True.intro,m⟩
  | cons c w ih =>
    rw [clear,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at g
    rw [List.length_cons,←Nat.add_assoc] at m
    have h := ih g.2 (m.tick c)
    exact ⟨⟨fun e => (m 0 (by omega)).trans (g.1.resolve_left (by simp [e])),h.1⟩,h.2⟩

theorem alert {w : Word} {x i n : Nat} {S : Set15}
    (h : low S x) (d : ∀v∈S,delivers w i v=true)
    (r : Rhythm w) (e : w.length=2*n) (l : 4+w.length≤15) :
    Strike (Recall.reverseAt (Recall.line w (ground 2) x) i) n := by
  have a := d _ h
  simp only [delivers,Bool.and_eq_true,decide_eq_true_eq] at a
  have m : Match (Recall.toggle x i) (Recall.toggle (x%32768) i) (4+w.length) := by
    intro j k
    rw [Recall.toggle,Recall.toggle,Nat.testBit_xor,Nat.testBit_xor,
      Watched.initial x 15 j (by omega)]
  obtain ⟨f,p⟩ := carry a.1 m
  rw [Recall.line,Recall.change]
  let y := Watched.Control.Store.feed w (Recall.toggle x i)
  have b : east (build (ground 2) y)=[true,false,true,true] := by
    change [y.testBit 0,y.testBit 1,y.testBit 2,y.testBit 3]=_
    unfold y
    rw [p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)]
    exact a.2
  have z := f.done (ground 2)
  rw [e] at z
  have u : Route (Recall.line w (ground 2) (Recall.toggle x i)) n (build (ground 2) y) :=
    ⟨z,z.eq,fun j k => Recall.beat r f _ _ (by omega)⟩
  exact u.strike (pulse b rfl rfl)

end Rule30.ForwardLoom.Cycle.Live

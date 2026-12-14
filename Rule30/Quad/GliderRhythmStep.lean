import Rule30.Quad.GliderRhythmLoad

/-!
A complete stage, including the write and a common physical
continuation. Replacing the slow launch bit by one is a separate
experiment and leaves all later operands unchanged.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Ruler
open Courier (Below rewind pull)

variable {x y : Row} {j : Int} {w : List Bool} {q : Bool}

theorem post (h : Below x (rewind (dummy j w) y j (service w)) (edge j w+1548))
    (p : Key x (edge j w+1548) q) :
    Port (frame x (service w)) j (result q w) ∧ Below (frame x (service w)) y j := by
  obtain ⟨ready,zero⟩ := setup j w y
  obtain ⟨hx,g⟩ := (ready.same h).gate p
  have e := parallel hx (ready.gate zero).1 (h.mono (by unfold edge;omega))
  refine ⟨g,?_⟩
  intro i hi
  exact (e i hi).trans (Courier.rewind_low _ _ _ _ _ hi)

theorem crossing (h : Below x (prep j w y) j) (p : Port x j q) :
    let k := next j w
    let t := service w+46*lag q w
    Quiet (frame x 1) k 42 t ∧ Has (frame x (duration w+46*lag q w)) k 20 0x7d57 := by
  have a := (setup (next j w) w y).1.same (by rw [offset];exact entered h)
  have b := a.full (q:=q) (by rw [offset];exact p.key (reserved h))
  rw [duration,Nat.add_assoc,add]
  exact b

theorem stage (h : Below x (prep j w y) j) (p : Port x j q) :
    Port (frame x (duration w)) (next j w) (result q w) ∧
    Below (frame x (duration w)) y (next j w) := by
  rw [duration,add]
  exact post (by rw [offset];exact entered h) (by rw [offset];exact p.key (reserved h))

theorem substitute (h : Below x (prep j w y) j) (p : Port x j true) :
    let z := Courier.set (frame x 1) (j-2) true
    Port (frame z (service w)) (next j w) (result false w) ∧
    Below (frame z (service w)) y (next j w) := by
  apply post
  · rw [offset]
    intro i hi
    rw [Courier.set,if_neg (by omega)]
    exact entered h _ hi
  rw [offset]
  apply (p.key (reserved h)).change
  · simp [Courier.set]
  · rw [Courier.set,if_neg (by omega)]
  rw [Courier.set,if_neg (by omega)]

end Rule30.Quad.Glider.Rhythm

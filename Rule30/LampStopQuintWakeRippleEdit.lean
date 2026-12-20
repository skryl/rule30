import Rule30.LampStopQuintWakeRippleEditGate
import Rule30.LampStopQuintWakeRippleTotal

/-!
A counterfactual at the same site and tick for every literal triple.
The entire installed suffix survives. Its incoming carry is replaced
by the opposite bit and all of the later *unedited* arithmetic follows.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Link.Edit
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def trial (x : Row) (m : Nat) (w : List Digit) :=
  flip (run (meeting x m w) 110) 40

def alternate (x : Row) (m : Nat) :=
  slide 480 (run (flip (run (plain x m) 110) 40) 1330)

variable {x : Row} {m : Nat} {i : Index} {b : Bool}

theorem patch (h : Meet.Generated x m b i) :
    Patch (plain x m) (-60) 320 (word0 b (lo i)) := by
  rw [plain,h.join]
  exact Meet.contact h.placed (by decide)

theorem measured (h : Meet.Generated x m b i) (w : List Digit) :
    run (meeting x m w) 110 40=lo i := by
  rw [corridor h w (by unfold start;omega)]
  exact pin (patch h)

private theorem lifted {c : Bool} (q : Pair x (-480) true c) :
    Pair (slide 480 x) 0 true c := movedPair 480 q

theorem opposite (h : Meet.Generated x m b i) :
    Pair (alternate x m) 0 true (!lo i) := by
  unfold alternate
  exact lifted (exit (patch h))

theorem handoff (h : Meet.Generated x m b i) (w : List Digit) :
    run (trial x m w) 1330=slide (-480) (load (alternate x m) w) := by
  funext z
  by_cases a : z<start
  · have g : ∀i<40,trial x m w i=run (meeting x m w) 110 i := by
      intro i e
      rw [trial,flip,decide_eq_false (by omega),Bool.xor_false]
    rw [sameWest 40 g _ _ (by unfold start at a;omega),←run_add,
      meeting,←run_add,show Meet.date (m+38)+(110+1330)=Meet.finish m by rw [time],
      Link.handoff h,slide,slide,west _ _ _ (by unfold start at a;omega),
      west _ _ _ (by unfold start at a;omega)]
  rw [slide,east _ _ _ (by unfold start at a;omega),alternate,slide,show z- -480-480=z by omega]
  apply light_cone
  intro y l _
  rw [trial,flip,flip,corridor h w (by omega)]

theorem read (h : Meet.Generated x m b i) (u : List Digit) (p : Digit) (w : List Digit) :
    run (trial x m (u++p::w)) (1330+(Ripple.time u+1352))
      (-860-↑(distance u))=sum (carry (!lo i) u) p := by
  rw [run_add,handoff h,moved,slide,
    show -860-↑(distance u)- -480= -380-↑(distance u) by omega]
  exact Ripple.read (opposite h) u p w

theorem finish (h : Meet.Generated x m b i) (w : List Digit) :
    Pair (run (trial x m w) (1330+Ripple.time w)) (-↑(distance w)-480)
      true (carry (!lo i) w) := by
  rw [run_add,handoff h,moved]
  exact movedPair (-480) (Ripple.finish (opposite h) w)

end Rule30.LampStop.Quint.Wake.Ripple.Link.Edit

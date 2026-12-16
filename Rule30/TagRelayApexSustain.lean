import Rule30.TagRelayApexFeedback

/-! If both alternate physical arrivals merge, the orbit of register
labels is independent of the erasure pattern. -/
namespace Rule30.TagRelay.Apex.Sustain
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Guardian (Mode)

structure Loop where
  finish : Finish
  k : Nat
  ok : k≤15
  merge : phase (finish.state 6) k=phase (finish.state 5) k

namespace Loop

def core (L : Loop) : Feedback.Loop := ⟨L.finish,L.k,L.ok⟩
abbrev program (L : Loop) := L.core.program
abbrev visit (L : Loop) := L.core.visit
abbrev tape (L : Loop) := L.core.tape
abbrev Prepared (L : Loop) := L.core.Prepared
def position (L : Loop) (i : Nibble) := Stream.state L.program i

variable (L : Loop) {x : Row} {i : Nibble}

theorem merged (i : Nibble) (a : Mode) :
    phase (L.finish.state (arriving i a)) L.k=phase (L.finish.state i) L.k := by
  rw [arriving]
  split
  · rename_i h
    rw [h.1,L.merge]
  rfl

theorem independent (e : Faults) (i : Nibble) (n : Nat) :
    L.core.state e i n=L.position i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Feedback.Loop.state,ih]
    exact L.merged _ _

theorem repeats (n : Nat) : Echo.Repeats L.program n :=
  L.core.repeats n

theorem clock (n : Nat) : Stream.clock L.program n=L.visit*n :=
  L.core.clock n

theorem encoding (choose : List Bool → Nibble) :
    ∃e : Encoding,∀w,L.Prepared (e.row w) (choose w) :=
  L.core.encoding choose

theorem launch (g : L.Prepared x i) : Ready x (L.finish.issue L.k L.tape) i :=
  L.core.launch g

theorem unchanged (g : L.Prepared x i) (a : Mode) (p : i≠5) :
    Guardian.clear a (run x 2066)=run x 2066 :=
  L.core.unchanged g a p

theorem returned (g : L.Prepared x i) (a : Mode) :
    L.Prepared (run (Guardian.clear a (run x 2066)) (Loss.remaining L.k)) (phase (L.finish.state i) L.k) := by
  rw [←L.merged i a]
  exact L.core.returned g a

theorem incoming (g : L.Prepared x i) (a : Mode) :
    Rule30.Packet.Has (HiddenTile.Fir.view
      (run (Guardian.clear a (run x 2066)) (1456+10*distance L.k)) (↑(distance L.k)-1182))
      0 38 (Apex.message (arriving i a)) :=
  L.core.incoming g a

end Loop
end Rule30.TagRelay.Apex.Sustain

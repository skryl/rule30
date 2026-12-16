import Rule30.DoubleTapePentRadixTripleStreamRead

/-! Each enabled result can be replaced independently. The two
replacements then become the gate operands. The inactive trajectory
always writes three zeros, even with high data on the next visit. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first shift replace)
open Pair (digits)
open Three (Pin)

def Out1 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pin x 2402 (tail2 g v y) first (emit1 h u)
def Out2 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pin x 1460 (tail3 g (Seven.close y)) first (emit2 h u v)
def Out3 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pin x 518 (Seven.close y) first (emit3 g h u v)

variable {x y : Row} {g : Gate} {h u v : Bool}

theorem In1.emit (s : In1 x y g h u v) : Out1 (run x 1025) y g h u v :=
  Triple.emit (post:=post1) (y:=tail2 g v y) s sizes.2.2.2.1 _ (exit1 h u)

theorem Out1.bit (s : Out1 x y g h u v) : x 2402=(h && u) :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out1.send (s : Out1 x y g h u v) (a : Bool) :
    In2 (run (replace x 2402 (h && a)) 1016) y g h a v := by
  apply Triple.send (z:=2402) (pre:=pre2) (post:=post2) (y:=tail3 g (Seven.close y))
    s sizes.2.1 (h && a) (pinB h a)
  rw [emit1,shifted]
  exact enter2 h a

theorem Out1.next (s : Out1 x y g h u v) : In2 (run x 1016) y g h u v := by
  have q := s.send u
  have w := Pin.same s
  rw [emit1,(digits _ _ _).1] at w
  rwa [w] at q

theorem In2.emit (s : In2 x y g h u v) : Out2 (run x 1025) y g h u v :=
  Triple.emit (post:=post2) (y:=tail3 g (Seven.close y)) s sizes.2.2.2.2 _ (exit2 h u v)

theorem Out2.bit (s : Out2 x y g h u v) : x 1460=(h && v) :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out2.send (s : Out2 x y g h u v) (b : Bool) :
    In3 (run (replace x 1460 (h && b)) 1016) y g h u b := by
  apply Triple.send (z:=1460) (pre:=pre3) (post:=post3 g) (y:=Seven.close y)
    s sizes.2.2.1 (h && b) (pinC h u b)
  rw [emit2,shifted]
  exact enter3 h u b

theorem Out2.next (s : Out2 x y g h u v) : In3 (run x 1016) y g h u v := by
  have q := s.send v
  have w := Pin.same s
  rw [emit2,(digits _ _ _).1] at w
  rwa [w] at q

theorem In3.emit (s : In3 x y g h u v) : Out3 (run x 1025) y g h u v :=
  Triple.emit (post:=post3 g) (y:=Seven.close y) s (last_size _) _ (exit3 g h u v)

theorem Out3.bit (s : Out3 x y g h u v) : x 518=(h && eval g u v) :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out3.send (s : Out3 x y g h u v) (c : Bool) :
    Packet (run (replace x 518 c) 1107) y (Pair.bits (h && u) (h && v) c) := by
  have q := Pin.taken s c
  rw [emit3,shifted] at q
  exact Seven.Released.close (x:=replace x 518 c) (i:=Pair.bits (h && u) (h && v) c) q

theorem Out3.finish (s : Out3 x y g h u v) :
    Packet (run x 1107) y (store g h u v) := by
  have q := s.send (h && eval g u v)
  have w := Pin.same s
  rw [emit3,(digits _ _ _).1] at w
  rwa [w] at q

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst

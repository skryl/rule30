import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkSource

/-!
The same header on an endless input train preserves every pulse on the low branch. On high, a clear needs only the leading six trits.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage
open Field.Pair.Trio
open Three (western)

variable {x : Tape} {n i w : Nat} {o : Op}

theorem Op.quiet (h : Distance x n i) (d : drop x n=o.slot stock) (a : o.test=false) :
    Distance x (n+o.rays) i := by
  have u : o.u=false := by unfold test fire at a;cases z : o.u <;> simp [z] at *
  have v : o.v=true := by unfold test fire at a;cases z : o.v <;> simp [z] at *
  rw [slot,u,v] at d
  change drop x n=prefixTape core (reserve 14 (o.rewards stock)) at d
  have t : drop (steps x (12*i)) n=prefixTape core (fillTrace (stack i)
      (reserve 14 (o.rewards stock))) := by
    rw [Repeat.before,show trace _ _ _=stack i from h,d]; exact shiftStock _ _ _
  have p : Distance x (n+262) i := Field.across h t
  have e := Field.endStock t
  rw [show Field.width core=262 by rfl,rewards,Words.choose,Words.setup,Reset.setup,
    fixed stable,fixed (prepend _ stable),materialStable _ (prepend _ stable),
    (Words.panel _ 0).shift,shiftStock] at e
  have g := (Words.panel _ 0).through p e
  have z := (Words.panel _ 0).after e
  rw [Words.length,Nat.zero_add] at g z
  rw [rays,←Nat.add_assoc,←Nat.add_assoc]
  exact Field.across g z

theorem Op.loud (hn : 2≤n) (h : Future x n (head true))
    (d : drop x n=o.slot stock) (a : o.test=true) :
    Future x (n+o.rays) ((stack (o.depth 0)).reverse++fence) := by
  apply encode _ d
  rw [show fire o.u o.v=true from a]
  exact clear hn h d a

variable {y : Row}

def Supply (y : Row) (w : Nat) := ∀i, Shows y w (stack i).reverse

theorem quiet (e : 2≤w) (h : Supply y w) (d : drop (western y) w=o.slot stock)
    (a : o.test=false) : Supply y (w+o.rays) := by
  intro k
  let m := 100+24*k
  have v := view y m
  have q := (v.history e (u:=(stack k).reverse)
    (by rw [List.length_reverse,stack,Field.train_size];unfold m;omega)).mpr (h k)
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at q
  have z := Op.quiet (i:=k) q ((v.tail (w:=w) (by omega)).trans d) a
  rw [Nat.add_assoc] at z
  exact (v.history (by omega) (by rw [List.length_reverse,stack,Field.train_size];unfold m;omega)).mp z.future

theorem loud (e : 2≤w) (h : Supply y w) (d : drop (western y) w=o.slot stock)
    (a : o.test=true) : Reset.Stored y (w+o.rays) (o.depth 0) := by
  let m := 100+24*o.depth 0
  have v := view y m
  have q := (v.history e (u:=(stack 1).reverse)
    (by rw [List.length_reverse,stack,Field.train_size];unfold m;omega)).mpr (h 1)
  have f : Future _ _ (head true++digits "201220") := q
  have p : Future (crop y m) (m+w) (head true) :=
    (Live.split (u:=(head true).reverse) (a:=digits "201220") f).1
  have z := Op.loud (by omega) p
    ((v.tail (w:=w) (by omega)).trans d) a
  rw [Nat.add_assoc] at z
  refine (v.history (by omega) ?_).mp z
  rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
  unfold m;omega

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit

import Rule30.BobbinLanesRouter

/-!
Even when the operations vary, any surviving preparation gives
one of just three six-site tails. The packet slots and admitted
value repeat with period three. These are physical register facts
and impose no periodicity on the whole row.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000
open HiddenTile.Ivy.Fifo (Word)
open Loop (window)
open Rule30.Packet (Has evolve)

def six (x : Row) (k : Nat) := window (run x (period*k+64013))
def image (i : Value) : Word :=
  let a := evolve (Ring.packet (Ring.code (items i))) 1
  [a.testBit 26,a.testBit 27,a.testBit 28,a.testBit 29,a.testBit 30,a.testBit 31]
def word (j : Nat) : Word :=
  if j%3=0 then Y++[false] else if j%3=1 then true::P else Z++[true]

variable {x y : Row} {p q : Program} {n m : Nat} {i s : Value} {op : Op}

theorem windowAt (g : Round x i op y) : window (Loop.early x)=image i := by
  have a := Ring.before (k:=15) (y:=Ring.finish op (back op y)) g.ring
  have h := a.after (m:=17+Four.span (Ring.code (items i))) 1 (by omega)
  have f (j : Nat) (l : j<46) : Loop.early x (2532+↑j)=
      (evolve (Ring.packet (Ring.code (items i))) 1).testBit j := by
    have a' : 29≤Four.span (Ring.code (items i)) :=
      (by decide +kernel : ∀ d : Nibble,29≤Four.span d) _
    have z := h j (by omega)
    rw [mount,HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view] at z
    rw [z,Loop.early]
    congr 1 <;> omega
  change [Loop.early x (2532+↑(26:Nat)),Loop.early x (2532+↑(27:Nat)),Loop.early x (2532+↑(28:Nat)),
      Loop.early x (2532+↑(29:Nat)),Loop.early x (2532+↑(30:Nat)),Loop.early x (2532+↑(31:Nat))]=_
  rw [f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide),
    f _ (by decide),f _ (by decide)]
  rfl

theorem actual (g : Station.Ready x p n i) (k : Nat) :
    six x k=image (state (maps p) n i k) := by
  rw [six,run_add]
  exact windowAt (g.after k).round

theorem trace (g : Station.Ready x p n i) (h : ¬detector.eventually x)
    {k : Nat} (l : 0<k) : six x k=word (offset i+k) := by
  rw [actual g,live g h,nominal,if_neg (by omega),slot,word]
  split <;> first | decide +kernel | split <;> decide +kernel

theorem samePhase (g : Station.Ready x p n i) (h : ¬detector.eventually x)
    (a : Station.Ready y q m s) (b : ¬detector.eventually y)
    {k r : Nat} (l : 0<k) (d : 0<r) :
    six x k=six y r ↔ (offset i+k)%3=(offset s+r)%3 := by
  rw [trace g h l,trace a b d,word,word]
  repeat' split
  all_goals simp [P,Y,Z] <;> omega

theorem register (g : Station.Ready x p n i) (h : ¬detector.eventually x)
    {k : Nat} (l : 0<k) :
    six x (k+3)=six x k ∧
    head x (k+3)=head x k ∧ secondSlot x (k+3)=secondSlot x k ∧
    thirdSlot x (k+3)=thirdSlot x k ∧ lastSlot x (k+3)=lastSlot x k ∧
    admit x (p (n+(k+3))) (k+3)=admit x (p (n+k)) k := by
  have u := g.slots k
  have a := g.slots (k+3)
  have d : queue p n i (k+3)=queue p n i k := by rw [queue,queue,periodic g h k l]
  refine ⟨(samePhase g h g h (by omega) l).mpr (by omega),?_,?_,?_,?_,?_⟩
  · rw [a.1,u.1,d]
  · rw [a.2.1,u.2.1,d]
  · rw [a.2.2.1,u.2.2.1,d]
  · rw [a.2.2.2,u.2.2.2,d]
  rw [←g.readback,←g.readback,(g.slots _).1,(g.slots (k+4)).1]
  rw [queue,queue,show k+3+4=k+4+3 by omega,periodic g h (k+4) (by omega)]

end Rule30.ForwardLoom.Bobbin.Lanes

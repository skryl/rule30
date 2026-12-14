import Rule30.Crossing.BankSpacing

/-!
Insert an input-independent number of 11 instructions between
successive destinations. At common sampling times all the addressed
packets hold their independent input pairs. After 23 ticks all show
the writes, concurrently, and three ticks later all read the XOR.
The computations producing the writes began at different times.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Switch (Pair stage)
open Packet

def ray (i : Nat) : Int := -42*((slot i:Int)+1)
def sweep (n : Nat) := 28*slot n
def view (x : Row) (n i t : Nat) := atSite (front x (sweep n+t)) (ray i)
def board (u v : Bool) (ps : List Pair) := seed u v (expand 0 ps)

theorem apart {i j : Nat} (lt : i < j) : ray j+5 < ray i := by
  have h := earlier lt
  have pos : 0 < lag (slot i) := Nat.pow_pos (by decide)
  rw [slot] at h
  unfold ray;omega

theorem timing (x : Row) (blank : ∀ j : Int, 5 < j → x j = false)
    {i n : Nat} (le : i ≤ n) (t : Nat) (j : Int) (lo : 0 ≤ j) :
    view x n i t j = view x i i t j := by
  obtain ⟨k,h⟩ := divides le
  have lt := earlier le
  have r := returns x blank (slot i+1) k (sweep i+t) (ray i+j) (by unfold ray;omega)
  rw [←h,show sweep i+t+28*(slot n-slot i) = sweep n+t by unfold sweep;omega] at r
  exact r

theorem onset (x : Row) (i : Nat) :
    view x i i 5 = atSite (front (stage x (slot i)) 5) (-42) := by
  rw [view,stage,Connect.local_eq,←combine]
  funext j
  rw [atSite,atSite,atSite,sweep]
  congr 1;unfold ray;omega

theorem arrival (x : Row) (i : Nat) :
    view x i i 28 = Switch.block.turn (stage x (slot i)) := by
  rw [view,←Switch.stage_step,stage,sweep,ray,show 28*(slot i+1) = 28*slot i+28 by omega]
  simp

theorem later (x : Row) (i : Nat) :
    view x i i 31 = front (Switch.block.turn (stage x (slot i))) 3 := by
  rw [←arrival,view,view,Connect.local_eq,←combine]

theorem transfer {x : Row} {i n : Nat} {u v : Bool}
    (blank : ∀ j : Int, 5 < j → x j = false) (le : i ≤ n) (t : Nat)
    (h : Switch.bank (view x i i t) u v) : Switch.bank (view x n i t) u v := by
  intro j hj
  rw [timing x blank le t _ (by omega)]
  exact h _ hj

theorem snapshot (u v : Bool) (as : List Pair) (p : Pair) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board u v (as++p::ps)
    let i := as.length
    let t := route (send (u,v) as) p
    Switch.bank (view x n i 5) p.1 p.2 ∧
    Switch.bank (view x n i 28) t.1 t.2 ∧
    view x n i 31 0 = (t.1 ^^ t.2) := by
  let x := board u v (as++p::ps)
  have blank : ∀ j : Int, 5 < j → x j = false := (fixed_tails u v _).2
  have h := reached u v (expand 0 as) (expand (0+as.length) (p::ps))
  rw [←expanded_append,expand] at h
  have len : (expand 0 as).length=slot as.length := by
    have z := expanded_length 0 as
    simpa [slot] using z
  rw [len] at h
  have q := h.next
  rw [merge _ _ p (expanded (u,v) 0 as)] at q
  refine ⟨transfer blank le _ ?_,transfer blank le _ ?_,?_⟩
  · rw [onset];exact h.input
  · rw [arrival];exact q.2
  rw [timing _ blank le _ _ (by decide),later]
  exact q.read.2.2

end Rule30.PhaseReader.Memory.Route.Banks

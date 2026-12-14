import Rule30.Preload

/-!
A destructive scheduled zero test. A signed displacement is converted into
a trit and an arbitrary command list can consume that trit on this orbit.
The preload depends on the list and the input length, never the count.
A second compiler emits the full unary countdown.
-/
namespace Rule30.ZeroTest
open Balance Packet Channel CountRail
open Weighted (Op Q cells pad)
open Square (Effect finish duration)
open Countdown (tick)

def copies (u : List Op) (r : Nat) := (List.replicate r u).flatten

variable {u : List Op} {n : Nat} {h : Int}

theorem repeated (e : Effect u 1 1 n h) (r : Nat) :
    Effect (copies u r) 1 1 (n*r) (h*↑r) := by
  induction r with
  | zero => constructor <;> simp [copies,finish,duration,cells]
  | succ r ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,Nat.mul_succ,Nat.add_comm,
      Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_comm]
    exact e.thenDo ih

theorem swap : Effect [1] 1 2 1 0 := by constructor <;> decide +kernel

theorem waits (n : Nat) :
    finish (List.replicate n pad) 2 = 2 ∧ duration (List.replicate n pad) 2 = 12*n ∧
    cells (List.replicate n pad) = 20*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,finish,duration,cells,
      show Weighted.act pad 2 = 2 by rfl,show Weighted.units pad 2 = 1 by rfl,
      show Weighted.width pad = 20 by rfl]
    rw [ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl, by omega, by omega⟩

def layout (u : List Op) (r p : Nat) := (copies u r ++ [1]) ++ List.replicate p pad

theorem layout_ok (e : Effect u 1 1 n h) (r p : Nat) :
    finish (layout u r p) 1 = 2 ∧
    cells (layout u r p) = 326*(n*r+1)+20*p ∧
    (beats (layout u r p) 1 : Int) = 18*↑(n*r+1) + h*↑r + ↑p := by
  have part := (repeated e r).thenDo swap
  obtain ⟨f,t,c⟩ := Square.append (copies u r++[1]) (List.replicate p pad) 1
  rw [part.state,(waits p).1] at f
  rw [part.state,(waits p).2.1,CountRail.ticks] at t
  rw [part.width,(waits p).2.2] at c
  refine ⟨f,c,?_⟩
  unfold layout
  have := part.time
  omega

/-- Round the nominal finish up to a multiple of 32 beats. -/
def slot (n : Nat) := (54*n+18+31)/32
def padding (n : Nat) := 32*slot n - (54*n+18)
def packets (u : List Op) := layout u 3 (padding u.length)
def bit (h : Int) : Q := if h = 0 then 0 else 1

theorem padded (e : Effect u 1 1 n h) :
    finish (packets u) 1 = 2 ∧
    cells (packets u) = 326*(3*n+1)+20*padding n ∧
    (beats (packets u) 1 : Int) = 32*↑(slot n)+3*h := by
  unfold packets
  rw [e.length]
  obtain ⟨f,c,b⟩ := layout_ok e 3 (padding n)
  refine ⟨f,by omega,?_⟩
  unfold padding slot at *
  omega

def encode (u : List Op) (v : List Token) :=
  Preload.seed 0 (slot u.length) 1 (packets u) v

theorem finite (e : Effect u 1 1 n h) (v : List Token) :
    (∀ i < -(↑(span v):Int)-24, encode u v i = false) ∧
    ∀ i ≥ (83:Int)+↑(326*(3*n+1)+20*padding n), encode u v i = false := by
  have tail := Preload.exterior 0 (slot u.length) 1 (packets u) v
  simpa [encode,(padded e).2.1] using tail

/-- The continuation may start with any certified packet. -/
theorem zero (e : Effect u 1 1 n h) (nonneg : 0 ≤ h) (v : List Token) :
    Ready (run (encode u v) (tick (slot n))) (↑(tick (slot n))) (reg (bit h)) v := by
  obtain ⟨f,_,t⟩ := padded e
  have z := Preload.ready (q:=1) (u:=packets u) 0 (slot n) v f (by omega)
  have eq : Preload.answer (slot n) (beats (packets u) 1) = bit h := by
    unfold Preload.answer bit
    split <;> split <;> simp_all <;> omega
  rw [eq,Int.zero_add] at z
  unfold encode
  rw [e.length]
  exact z

theorem execute (e : Effect u 1 1 n h) (nonneg : 0 ≤ h) (v : List Op) :
    let t := tick (slot n)+duration v (bit h)
    Ready (run (encode u (v.map token)) t) (↑t-↑(cells v))
      (reg (finish v (bit h))) [] := by
  dsimp only
  have input := zero e nonneg (v.map token ++ [])
  rw [List.append_nil] at input
  rw [run_add, Int.natCast_add,← width_sum v]
  exact (CountRail.pass (bit h) v).run (v:=[]) (by simpa)

/-- A second packet distinguishes zero from a positive displacement by
running for 216 or 228 ticks. No observer redirects execution. -/
theorem respond (e : Effect u 1 1 n h) (nonneg : 0 ≤ h) :
    let t := tick (slot n)+(if h = 0 then 432 else 444)
    Ready (run (encode u ([1,Weighted.plus].map token)) t)
      (↑t-652) (reg (bit h)) [] := by
  have z := execute e nonneg [1,Weighted.plus]
  have d : duration [1,Weighted.plus] (bit h) = (if h = 0 then 432 else 444) ∧
      finish [1,Weighted.plus] (bit h) = bit h := by
    unfold bit
    split <;> decide
  dsimp only at z ⊢
  rw [d.1,d.2] at z
  exact z

theorem signed (w : List Sign) (nonneg : 0 ≤ height w) (v : List Token) :
    let t := tick (slot (2*w.length))
    Ready (run (encode (Balance.pass w) v) t) (↑t) (reg (bit (height w))) v := by
  have e : Effect (Balance.pass w) 1 1 (2*w.length) (height w) := Square.pass_effect w 1
  exact zero e nonneg v

theorem counts (w : List Sign) (v : List Token) :
    let t := tick (slot (Square.packets w.length))
    Ready (run (encode (Square.program w) v) t) (↑t)
      (reg (if w.count .pos = w.count .neg then 0 else 1)) v := by
  have z := zero (Square.program_effect w) (by omega) v
  have eq : (↑(Square.score w):Int) = 0 ↔ w.count .pos = w.count .neg := by
    rw [← Square.score_zero]; omega
  simpa [bit,eq] using z

def full (u : List Op) := layout u 32 14
def base (n : Nat) := 18*n+1
def unary (u : List Op) := Countdown.encoded 0 (fun _ => false) 1 (full u)

/-- The clock reads 1 at every scheduled poll before the arrival and
0 at the arrival. The same trajectory covers the entire interval. -/
theorem series (e : Effect u 1 1 n h) (a : Nat) (ha : (a : Int) = ↑(base n) + h) :
    ∀ i ≤ a, Has (run (unary u) (tick i)) (↑(tick i)) 16
      (trit.state (if i < a then 1 else 0)) := by
  obtain ⟨f,_,b⟩ := layout_ok e 32 14
  have m : beats (full u) 1 = 32*a := by unfold base at ha; unfold full; omega
  intro i hi
  have init := Countdown.init 0 (fun _ => false) 1 (full u)
  simpa [unary] using init.poll f a m i hi

theorem countdown (e : Effect u 1 1 n h) (nonneg : 0 ≤ h) (k : Nat) (hk : ↑k ≤ h) :
    let t := tick (base n+k)
    Has (run (unary u) t) (↑t) 16 (trit.state (if ↑k = h then 0 else 1)) := by
  have z := series e (base n+h.toNat) (by omega) (base n+k) (by omega)
  rw [show (if base n+k < base n+h.toNat then (1:Q) else 0) =
    (if ↑k = h then 0 else 1) by split <;> split <;> first | rfl | omega] at z
  exact z

theorem signs (w : List Sign) (nonneg : 0 ≤ height w) (k : Nat) (hk : ↑k ≤ height w) :
    let t := tick (36*w.length+1+k)
    Has (run (unary (Balance.pass w)) t) (↑t) 16 (trit.state (if ↑k = height w then 0 else 1)) := by
  have e : Effect (Balance.pass w) 1 1 (2*w.length) (height w) := Square.pass_effect w 1
  rw [show 36*w.length+1 = base (2*w.length) by unfold base; omega]
  exact countdown e nonneg k hk

end Rule30.ZeroTest

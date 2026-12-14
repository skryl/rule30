import Rule30.Accumulator
import Rule30.ZeroTest

/-!
A stream of zero tests with a control bit carried between successive
unbounded operands. Each stage shifts its incoming count by -1, 0, or 1
when the previous result is set. The shifted count must be nonnegative.
The next trit is zero exactly when that count is zero. A stage consumes
its operand. The next stage receives a fresh operand from the initial
row and the result trit from this orbit.
-/
namespace Rule30.CounterProgram
open Packet Countdown CountRail
open Weighted (Op Q cells pad)
open Preload (Before Bits)

def reg (b : Bool) : Q := if b then 1 else 0

structure Stage where
  code : List Op
  nominal : Nat
  value : Bool → Nat
  valid : ∀ b,
    Square.finish code (reg b) = 2 ∧
    beats code (reg b) = 32*nominal + 3*value b

def Stage.width (s : Stage) := 67 + cells s.code
def Stage.ticks (s : Stage) := tick s.nominal
def Stage.action (s : Stage) (b : Bool) := decide (0 < s.value b)

/-- Place a whole future program before the new header in the phase
it will need at the scheduled time. No incoming bit is consulted. -/
def Stage.prepend (s : Stage) (v : Bits) : Bits := fun i =>
  if i < cells s.code + 40 then Channel.back (s.code.map token) i
  else if i < s.width then header.testBit (s.width-1-i)
  else Preload.plan (Preload.sample s.nominal) v (i-s.width)

def width : List Stage → Nat
  | [] => 0
  | s::ss => s.width + width ss

def data : List Stage → Bits
  | [] => fun _ => false
  | s::ss => s.prepend (data ss)

structure Ready (x : Row) (j : Int) (b : Bool) (ss : List Stage) : Prop where
  program : Before x j (width ss) (data ss)
  state : Has x j 16 (trit.state (reg b))

variable {x : Row} {j : Int} {b : Bool} {s : Stage} {ss : List Stage}

private theorem Ready.load (h : Ready x j b (s::ss)) :
    Loaded x (j-s.width) (reg b) s.code ∧
    Before x (j-s.width) (width ss) (Preload.plan (Preload.sample s.nominal) (data ss)) := by
  have stream := h.program
  rw [width,data] at stream
  have initial : Before x j (cells s.code + 40) (Channel.back (s.code.map token)) := by
    intro i hi
    rw [stream i (by unfold Stage.width; omega),Stage.prepend,if_pos hi]
  have clock : Has x (j-s.width) 27 header := by
    intro i hi
    have large : cells s.code + 40 ≤ s.width-1-i := by unfold Stage.width; omega
    have small : s.width-1-i < s.width := by unfold Stage.width; omega
    have v := stream (s.width-1-i) (by omega)
    rw [Stage.prepend,if_neg (by omega),if_pos small,
      show s.width-1-(s.width-1-i) = i by omega,
      show j-1-↑(s.width-1-i) = j-↑s.width+↑i by omega] at v
    exact v.symm
  have guarded : Has x (j-s.width+27) 40 guard := by
    intro i hi
    have p := initial (cells s.code+(39-i)) (by omega)
    have tail := Channel.back_append (s.code.map token) [] (39-i)
    rw [List.append_nil,width_sum] at tail
    have ok : ∀ k : Fin 40, guard.testBit k.val =
        Channel.back [] (39-k.val) := by decide +kernel
    rw [tail,show j-1-↑(cells s.code+(39-i)) = j-↑s.width+27+↑i by
      unfold Stage.width; omega] at p
    exact (ok ⟨i,hi⟩).trans p.symm
  refine ⟨⟨clock,guarded,?_⟩,?_⟩
  · rw [show j-↑s.width+27+40+↑(cells s.code) = j by unfold Stage.width; omega]
    refine ⟨Preload.Before.tape _ ?_,h.state⟩
    rw [width_sum]
    exact fun i hi => initial i (by omega)
  · intro i hi
    have p := stream (s.width+i) (by omega)
    rw [Stage.prepend,if_neg (by unfold Stage.width; omega),if_neg (by omega),
      Nat.add_sub_cancel_left,
      show j-1-↑(s.width+i) = j-↑s.width-1-↑i by omega] at p
    exact p

/-- One physical zero test returns an actual input register and the
entire preloaded continuation at the next stage. -/
theorem Ready.next (h : Ready x j b (s::ss)) :
    Ready (run x s.ticks) (j-↑s.width+↑s.ticks) (s.action b) ss := by
  obtain ⟨init,future⟩ := h.load
  obtain ⟨finalReg,time⟩ := s.valid b
  have phases : Preload.Scheduled x (j-↑s.width) (Preload.sample s.nominal) := by
    intro i hi
    unfold Preload.sample at hi
    by_cases z : s.value b = 0
    · exact init.extended finalReg s.nominal (by omega) i hi
    exact init.trace i (by omega)
  have output := future.execute phases
  rw [show s.ticks = 12*(32*s.nominal+3) by unfold Stage.ticks tick; omega]
  refine ⟨output,?_⟩
  by_cases z : s.value b = 0
  · rw [Stage.action,reg,if_neg (by simp [z])]
    exact init.final finalReg s.nominal (by omega)
  · have good := init.trace (32*s.nominal+3) (by omega)
    rw [Countdown.cycle] at good
    rw [Stage.action,reg,if_pos (by simp; omega)]
    exact good.replace (by decide) slow

def time : List Stage → Nat
  | [] => 0
  | s::ss => s.ticks + time ss

def result : Bool → List Stage → Bool
  | b, [] => b
  | b, s::ss => result (s.action b) ss

theorem Ready.execute {v : List Stage} (h : Ready x j b (ss++v)) :
    Ready (run x (time ss)) (j-↑(width ss)+↑(time ss)) (result b ss) v := by
  induction ss generalizing x j b with
  | nil => simpa [width,time,result,run]
  | cons c ss ih =>
    rw [List.cons_append] at h
    rw [time,width,result,run_add,
      show j-↑(c.width+width ss)+↑(c.ticks+time ss) =
        j-↑c.width+↑c.ticks-↑(width ss)+↑(time ss) by omega]
    exact ih h.next

def seed (b : Bool) (ss : List Stage) : Row := fun i =>
  if i < -(↑(width ss) : Int) then false
  else if i < 0 then data ss (-1-i).toNat
  else if i < 16 then (trit.state (reg b)).testBit i.toNat else false

theorem start (b : Bool) (ss : List Stage) : Ready (seed b ss) 0 b ss := by
  constructor
  · intro i hi
    rw [seed,if_neg (by omega),if_pos (by omega),
        show (-1-(0-1-↑i) : Int).toNat = i by omega]
  · intro i hi
    rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    simp

theorem blank (b : Bool) (ss : List Stage) :
    (∀ i < -(↑(width ss):Int), seed b ss i = false) ∧ ∀ i ≥ 16, seed b ss i = false := by
  constructor
  · intro i hi
    rw [seed,if_pos hi]
  · intro i hi
    rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem observe (b : Bool) (ss v : List Stage) :
    run (seed b (ss++v)) (time ss) (↑(time ss)-↑(width ss)+8) = result b ss := by
  have hit := ((start b (ss++v)).execute (ss:=ss) (v:=v)).state 8 (by decide)
  have tap : ∀ b, (trit.state (reg b)).testBit 8 = b := by decide +kernel
  rw [tap,show (0:Int)-↑(width ss)+↑(time ss)+↑(8:Nat) =
      ↑(time ss)-↑(width ss)+8 by omega] at hit
  exact hit.symm

open Balance (Sign)

/-- This prefix adds a phase-dependent delay and then resets the trit
to 1 so the same operand can run on either incoming bit. -/
def adjust (d : Sign) : List Op :=
  ZeroTest.copies (Balance.pair d) 3 ++ [1,2]

def delta (d : Sign) (b : Bool) : Int := if b then Square.weight d else 0

theorem adjust_ok (d : Sign) (b : Bool) :
    Square.Effect (adjust d) (reg b) 1 8 (3*delta d b) := by
  cases d <;> cases b <;> constructor <;> decide +kernel

def slot (n : Nat) := (54*n+162+31)/32
def padding (n : Nat) := 32*slot n-(54*n+162)
def program (u : List Op) (d : Sign) :=
  ((adjust d ++ ZeroTest.copies u 3) ++ [1]) ++ List.replicate (padding u.length) pad

variable {u : List Op} {n : Nat} {h : Int}

theorem timing (e : Square.Effect u 1 1 n h) (d : Sign) (b : Bool) :
    Square.finish (program u d) (reg b) = 2 ∧
    cells (program u d) = 326*(3*n+9)+20*padding n ∧
    (beats (program u d) (reg b) : Int) = 32*↑(slot n)+3*(h+delta d b) := by
  have part := ((adjust_ok d b).thenDo (ZeroTest.repeated e 3)).thenDo ZeroTest.swap
  obtain ⟨f,t,c⟩ := Square.append ((adjust d ++ ZeroTest.copies u 3) ++ [1])
    (List.replicate (padding u.length) pad) (reg b)
  rw [part.state,(ZeroTest.waits _).1] at f
  rw [part.state,(ZeroTest.waits _).2.1,CountRail.ticks] at t
  rw [part.width,(ZeroTest.waits _).2.2] at c
  unfold program
  refine ⟨f,?_,?_⟩
  · rw [e.length] at c ⊢
    omega
  · have dur := part.time
    rw [e.length] at t ⊢
    unfold padding slot at *
    omega

def instruction (d : Sign) (e : Square.Effect u 1 1 n h)
    (ok : ∀ b, 0 ≤ h+delta d b) : Stage where
  code := program u d
  nominal := slot n
  value := fun b => (h+delta d b).toNat
  valid := by
    intro b
    have z := timing e d b
    have := ok b
    exact ⟨z.1,by omega⟩

theorem action (b : Bool) (d : Sign) (e : Square.Effect u 1 1 n h)
    (ok : ∀ b, 0 ≤ h+delta d b) :
    (instruction d e ok).action b = decide (0 < h+delta d b) := by
  unfold instruction Stage.action
  simp
  omega

theorem layout (d : Sign) (e : Square.Effect u 1 1 n h)
    (ok : ∀ b, 0 ≤ h+delta d b) :
    (instruction d e ok).width = 67 + 326*(3*n+9)+20*padding n ∧
    (instruction d e ok).ticks = 12*(32*slot n+3) := by
  unfold Stage.width Stage.ticks instruction
  simp only [tick,(timing e d false).2.1]
  constructor <;> omega

/-- A square operand has no sign restriction. On its increment mode,
the previous result is added to the actual operand before the test. -/
def square (w : List Sign) : Stage :=
  instruction .pos (Square.program_effect w) (by
    intro b
    cases b <;> simp [delta,Square.weight] <;> omega)

theorem square_value (w : List Sign) (b : Bool) :
    (square w).value b = Square.score w + b.toNat := by
  cases b <;> simp [square,instruction,delta,Square.weight]

theorem square_action (w : List Sign) (b : Bool) :
    (square w).action b = (b || decide (w.count .pos ≠ w.count .neg)) := by
  rw [Stage.action,square_value]
  cases b with
  | true => simp
  | false =>
    simp only [Bool.toNat_false,Nat.add_zero,Bool.false_or]
    have eq := Square.score_zero w
    simp [Nat.pos_iff_ne_zero,ne_eq,eq]


/-- The adjusted value determines the actual finishing time of this
rail, including when a later stage has already started. -/
def Stage.arrival (s : Stage) (b : Bool) := 12*(32*s.nominal+3*s.value b)

theorem Ready.arrival (h : Ready x j b (s::ss)) :
    let t := s.arrival b
    Has (run x t) (j-↑s.width+↑t+67) 16 (trit.state 2) := by
  have rail := h.load.1.program.complete.2
  obtain ⟨state,delay⟩ := s.valid b
  rw [state,delay] at rail
  dsimp only [Stage.arrival]
  rwa [show j-↑s.width+27+↑(12*(32*s.nominal+3*s.value b))+40 =
    j-↑s.width+↑(12*(32*s.nominal+3*s.value b))+67 by omega] at rail

theorem stage_arrival (b : Bool) (ss : List Stage) (s : Stage) (rest : List Stage) :
    let t := time ss + s.arrival (result b ss)
    Has (run (seed b (ss++s::rest)) t) (↑t-↑(width ss)-↑s.width+67) 16 (trit.state 2) := by
  have ready := (start b (ss++s::rest)).execute (ss:=ss) (v:=s::rest)
  dsimp only
  rw [run_add,show ↑(time ss + s.arrival (result b ss))-(↑(width ss):Int)-↑s.width+67 =
    0-↑(width ss)+↑(time ss)-↑s.width+↑(s.arrival (result b ss))+67 by omega]
  exact ready.arrival

/-- Signed words may be in any order. Neither the placement nor the
phase schedule sees the signed total or the incoming bit. -/
def operand (d : Sign) (w : List Sign)
    (ok : ∀ b, 0 ≤ Balance.height w + delta d b) : Stage :=
  instruction d (u:=Balance.pass w)
    (show Square.Effect (Balance.pass w) 1 1 (2*w.length) (Balance.height w) from
      Square.pass_effect w 1) ok

theorem operand_value (d : Sign) (w : List Sign)
    (ok : ∀ b, 0 ≤ Balance.height w + delta d b) (b : Bool) :
    ((operand d w ok).value b : Int) = Balance.height w + delta d b := by
  unfold operand instruction
  simp only [Int.toNat_of_nonneg (ok b)]

theorem increment (w : List Sign) (ok : 0 ≤ Balance.height w) (b : Bool) :
    let s := operand .pos w (by intro q; cases q <;> simp [delta,Square.weight] <;> omega)
    (s.value b : Int) = Balance.height w + b.toNat := by
  dsimp only
  rw [operand_value]
  cases b <;> simp [delta,Square.weight]

theorem decrement (w : List Sign) (ok : 1 ≤ Balance.height w) (b : Bool) :
    let s := operand .neg w (by intro q; cases q <;> simp [delta,Square.weight] <;> omega)
    (s.value b : Int) = Balance.height w - b.toNat := by
  dsimp only
  rw [operand_value]
  cases b <;> simp [delta,Square.weight]
  omega


/-! The initial row can contain just one copy of an arbitrary body.
A long enough guard interval restores that exact copy between polls.
The exponential stride is a sufficient bound, not an efficient clock. -/

def stride (n gap : Nat) := 2^n * (gap+1)

def location (n gap k : Nat) := tick (stride n gap * k)

theorem separated (n gap k : Nat) :
    location n gap k + gap < location n gap (k+1) := by
  have h : gap+1 ≤ stride n gap :=
    Nat.le_mul_of_pos_left (gap+1) (Nat.pow_pos (by decide))
  unfold location tick
  rw [Nat.mul_succ]
  omega

private theorem recovered {v : Bits} {n gap k : Nat}
    (initial : Before x j n v)
    (continuous : Preload.Scheduled x j (32*(stride n gap*k))) :
    Before (run x (12*(32*(stride n gap*k)))) (Countdown.edge j (32*(stride n gap*k))) n v := by
  have image := Accumulator.along initial continuous
  rw [← Accumulator.steps] at image
  have cycle := (Arithmetic.packet (Accumulator.stream 32)).repeats n ((gap+1)*k) v
  rw [← Nat.mul_assoc] at cycle
  exact fun i hi => (image i hi).trans (cycle i hi)

theorem restored {v : Bits} {n gap count : Nat} {ops : List Op} {q : Q}
    (source : Loaded x j q ops)
    (last : Square.finish ops q = 2)
    (delay : beats ops q = 32*(stride n gap*count))
    (pre : Before x j n (Preload.plan 3 v)) (k : Nat) (hk : k ≤ count) :
    let t := location n gap k
    Before (run x t) (j+↑t) n v ∧
      Has (run x t) (j+↑t) 16 (trit.state (reg (decide (k < count)))) := by
  have base := Nat.mul_le_mul_left (stride n gap) hk
  have pos : 0 < stride n gap := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have schedule := source.extended last _ delay
  have saved := recovered (gap:=gap) (k:=k) pre (fun i hi => schedule i (by omega))
  have short : Preload.Scheduled (run x (12*(32*(stride n gap*k))))
      (Countdown.edge j (32*(stride n gap*k))) 3 := by
    intro i hi
    have z := schedule (32*(stride n gap*k)+i) (by omega)
    rw [Countdown.cycle,Nat.mul_add,run_add] at z
    unfold Countdown.edge at *
    rw [Nat.mul_add,Int.natCast_add,← Int.add_assoc] at z
    exact z
  dsimp only
  constructor
  · have ok := saved.execute short
    rw [← run_add] at ok
    unfold Countdown.edge at ok
    rw [Int.add_assoc,← Int.natCast_add,
      show 12*(32*(stride n gap*k))+12*3 = location n gap k by unfold location tick; omega] at ok
    exact ok
  · have qout := source.poll last _ delay _ base
    simpa only [location,reg,decide_eq_true_eq,Nat.mul_lt_mul_left pos] using qout

def repeating (count : Nat) (ss : List Stage) : Row :=
  let v : Row := fun i =>
    if i < -(↑(width ss) : Int) then false else Preload.plan 3 (data ss) (-1-i).toNat
  Countdown.encoded 0 v 2 (List.replicate (32*(stride (width ss) (time ss)*count)) pad)

theorem repeat_ready (count : Nat) (ss : List Stage) (k : Nat) (hk : k ≤ count) :
    let t := location (width ss) (time ss) k
    Ready (run (repeating count ss) t) (↑t) (decide (k < count)) ss := by
  let n := 32*(stride (width ss) (time ss)*count)
  have start : Loaded (repeating count ss) 0 2 (List.replicate n pad) := init _ _ _ _
  have pre : Before (repeating count ss) 0 (width ss) (Preload.plan 3 (data ss)) := by
    intro i hi
    rw [repeating]
    rw [(Countdown.exterior _ _ _ _).1 _ (by omega)]
    simp only [if_neg (show ¬(0-1-↑i : Int) < -↑(width ss) by omega),show (-1-(0-1-↑i):Int).toNat = i by omega]
  obtain ⟨last,duration,_⟩ := ZeroTest.waits n
  rw [CountRail.ticks] at duration
  have delay : beats (List.replicate n pad) 2 = n := by omega
  have ok := restored (gap:=time ss) start last delay pre k hk
  dsimp only at ok
  rw [Int.zero_add] at ok
  exact ⟨ok.1,ok.2⟩

/-- One physical run executes the entire body count+1 times. The input
bit is 1 for each of the first count executions and 0 for the last.
Every run finishes strictly before the next entry time. -/
theorem repeat_result (count : Nat) (ss : List Stage) (k : Nat) (hk : k ≤ count) :
    let start := location (width ss) (time ss) k
    let t := start + time ss
    t < location (width ss) (time ss) (k+1) ∧
    run (repeating count ss) t (↑t-↑(width ss)+8) = result (decide (k < count)) ss := by
  dsimp only
  refine ⟨separated _ _ _,?_⟩
  have initial := repeat_ready count ss k hk
  dsimp only at initial
  have out := (Ready.execute (ss:=ss) (v:=[])
      (x:=run (repeating count ss) (location (width ss) (time ss) k))
      (j:=↑(location (width ss) (time ss) k)) (b:=decide (k<count))
      (by simpa)).state 8 (by decide)
  have tap : ∀ b, (trit.state (reg b)).testBit 8 = b := by decide +kernel
  rw [tap,← run_add] at out
  rw [out]
  congr 1
  omega

theorem repeating_finite (count : Nat) (ss : List Stage) :
    (∀ i < -(↑(width ss) : Int), repeating count ss i = false) ∧
    ∀ i ≥ (83:Int)+↑(640*(stride (width ss) (time ss)*count) : Nat), repeating count ss i = false := by
  constructor
  · intro i hi
    rw [repeating,(Countdown.exterior _ _ _ _).1 _ (by omega)]
    simp only [if_pos hi]
  · intro i hi
    unfold repeating
    apply (Countdown.exterior _ _ _ _).2
    rw [(ZeroTest.waits _).2.2]
    omega

/-- The outer loop can use an unknown operand. The number of copies and
padding depend on the body only. The warm-up is 18*n+1 iterations for
an n-command source. Each later positive entry accounts for one unit. -/
def outer (u : List Op) (ss : List Stage) :=
  let r := 32 * stride (width ss) (time ss)
  ZeroTest.layout u r (r-18)

def nested (u : List Op) (ss : List Stage) : Row :=
  let v : Row := fun i =>
    if i < -(↑(width ss) : Int) then false else Preload.plan 3 (data ss) (-1-i).toNat
  Countdown.encoded 0 v 1 (outer u ss)

private theorem outer_ok {h : Nat} (e : Square.Effect u 1 1 n (↑h)) (ss : List Stage) :
    Square.finish (outer u ss) 1 = 2 ∧
    beats (outer u ss) 1 = 32*(stride (width ss) (time ss)*(18*n+1+h)) := by
  let s := stride (width ss) (time ss)
  have pos : 0 < s := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨f,_,delay⟩ := ZeroTest.layout_ok e (32*s) (32*s-18)
  refine ⟨f,?_⟩
  change beats (ZeroTest.layout u (32*s) (32*s-18)) 1 = 32*(s*(18*n+1+h))
  rw [Nat.mul_add,Nat.mul_add s,Nat.mul_one,
    show s*(18*n) = 18*(n*s) by rw [Nat.mul_comm s,Nat.mul_assoc],
    show s*h = h*s by rw [Nat.mul_comm]]
  rw [show n*(32*s) = 32*(n*s) by rw [← Nat.mul_assoc,Nat.mul_comm n, Nat.mul_assoc],
      show (↑h : Int) * ↑(32*s) = 32*↑(h*s) by
        simp only [Int.natCast_mul]
        rw [← Int.mul_assoc,Int.mul_comm (↑h : Int),Int.mul_assoc]; rfl] at delay
  omega

theorem nested_ready {h : Nat} (e : Square.Effect u 1 1 n (↑h))
    (ss : List Stage) (k : Nat) (hk : k ≤ h) :
    let t := location (width ss) (time ss) (18*n+1+k)
    Ready (run (nested u ss) t) (↑t) (decide (k < h)) ss := by
  have start : Loaded (nested u ss) 0 1 (outer u ss) := init _ _ _ _
  have pre : Before (nested u ss) 0 (width ss) (Preload.plan 3 (data ss)) := by
    intro i hi
    rw [nested,(Countdown.exterior _ _ _ _).1 _ (by omega)]
    simp only [if_neg (show ¬(0-1-↑i : Int) < -↑(width ss) by omega),
      show (-1-(0-1-↑i):Int).toNat = i by omega]
  obtain ⟨last,delay⟩ := outer_ok e ss
  have ok := restored start last delay pre (18*n+1+k) (by omega)
  dsimp only at ok
  simp only [Int.zero_add,Nat.add_lt_add_iff_left] at ok
  exact ⟨ok.1,ok.2⟩

end Rule30.CounterProgram

import Rule30.ZeroTest
import Rule30.Locality

/-!
An unbounded unary countdown with four raw register bits. The body
variant performs Toffoli on every positive step. The exit variant
performs Toffoli only when the count reaches zero. Both variants raise
site +13 on exit. A step is 3072 ordinary ticks, moving right by one
site per tick. The instruction sequence and data are present at tick zero.
-/
namespace Rule30.ToffoliCountdown
open Packet Plan.Packed CountRail
open Weighted (Op pad cells width code chunk chunk_sound)

abbrev Data := Fin 16

/-- Raw bits in increasing site order are target, spare, and two controls. -/
def toffoli (r : Data) : Data :=
  if 12 ≤ r.val then Fin.ofNat' 16 (r.val ^^^ 1) else r

theorem truth (r : Data) :
    (toffoli r).val.testBit 0 =
        (r.val.testBit 0 ^^ (r.val.testBit 2 && r.val.testBit 3)) ∧
    (toffoli r).val / 2 = r.val / 2 ∧ toffoli (toffoli r) = r := by
  decide +revert +kernel

/-- With onExit set, the body is identity and the exit is Toffoli. -/
def body (onExit : Bool) (r : Data) := if onExit then r else toffoli r
def leave (onExit : Bool) (r : Data) := if onExit then toffoli r else r

/-- Two fixed 123-cell controller words. Physical site order is low bit first. -/
def controller (m : Bool) :=
  if m then 0x7e38162af6e48fcfcf428e07c746c55 else 0x7e3816262075c5e86dd7e8d9ef6c9d1

def machine (m : Bool) (r : Data) := join 1 4 r.val (controller m)

def stopped (onExit : Bool) (r : Data) :=
  join 1 4 r.val (if onExit then 0x313 else 0x28c)

def beat (v : Nat) := evolve (join 1 127 v guard) 12 &&& ones 127

/-- Force each packed 12-tick result before the next kernel calculation. -/
def advance (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => match beat v with
    | 0 => advance 0 k
    | n+1 => advance (n+1) k

theorem advance_next (v k : Nat) : advance v (k+1) = advance (beat v) k := by
  rw [advance]
  cases beat v <;> rfl

/-- First 214 padding beats put the swap next to the trit. -/
def finish : List Op := 1 :: List.replicate 14 pad

def strip : List Op → Nat → Nat
  | [], v => v
  | c::cs, v => strip cs (join 1 (width c) (code c) v)

def endData (m : Bool) (r : Data) :=
  join 1 127 (advance (machine m r) 214)
    (join 1 40 guard (strip finish (trit.state 1)))

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private theorem live (m : Bool) (r : Data) :
    agree 127 (advance (machine m r) 256) (machine m (body m r)) = true := by
  decide +revert +kernel

private theorem exit_ok (m : Bool) (r : Data) :
    14 ≤ (chunk 789 (endData m r) 168).1 ∧
    agree 14 (chunk 789 (endData m r) 168).2 (stopped m (leave m r)) = true := by
  decide +revert +kernel

def program (h : Nat) := List.replicate (214+256*h) pad ++ finish

structure State (x : Row) (a : Int) (m : Bool) (r : Data) (h : Nat) : Prop where
  field : Has x a 127 (machine m r)
  rail : Supply x (a+127) 1 (program h)

variable {x : Row} {a : Int} {m : Bool} {r : Data} {h : Nat}

private theorem packed {u : List Op} {n v : Nat}
    (h : Channel.Tape x (a+↑(cells u)) (u.map token))
    (endWord : Has x (a+↑(cells u)) n v) :
    Has x a (cells u+n) (strip u v) := by
  induction u generalizing n v with
  | nil => simpa [strip,cells] using endWord
  | cons c u ih =>
    rw [cells,Int.natCast_add,List.map_cons,Channel.Tape,
      show (token c).len = width c by rfl,
      show (token c).data = code c by rfl,
      show a+(↑(width c)+↑(cells u))-↑(width c) = a+↑(cells u) by omega] at h
    rw [cells,Int.natCast_add,
      show a+(↑(width c)+↑(cells u)) = a+↑(cells u)+↑(width c) by omega] at endWord
    rw [cells,strip,show width c+cells u+n = cells u+(width c+n) by omega]
    exact ih h.2 (h.1.append endWord)

private theorem wait {v : Nat} {u : List Op} {k : Nat}
    (left : Has x a 127 v)
    (h : Supply x (a+127) 1 (List.replicate k pad ++ u)) :
    Has (run x (12*k)) (a+↑(12*k)) 127 (advance v k) ∧
    Supply (run x (12*k)) (a+↑(12*k)+127) 1 u := by
  induction k generalizing x a v with
  | zero => simpa [advance,run] using And.intro left h
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at h
    have w := (left.append h.guarded).after (m:=127) 12 (by decide)
    have next : Has (run x 12) (a+12) 127 (beat v) := by
      intro i hi
      rw [beat,Nat.testBit_and,show (ones 127).testBit i = true by simp [hi],Bool.and_true]
      exact w i hi
    have supply : Supply (run x 12) (a+12+127) 1 (List.replicate k pad ++ u) := by
      rw [show a+12+127 = a+127+12 by omega]
      exact h.next.2
    rw [advance_next,show 12*(k+1) = 12+12*k by omega,run_add,Int.natCast_add,
      ← Int.add_assoc]
    exact ih next supply

private theorem replicate_plus (m n : Nat) :
    List.replicate (m+n) pad = List.replicate m pad ++ List.replicate n pad := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem State.positive (s : State x a m r (h+1)) :
    State (run x 3072) (a+3072) m (body m r) h := by
  have rail := s.rail
  rw [program,show 214+256*(h+1) = 256+(214+256*h) by omega,
    replicate_plus,List.append_assoc] at rail
  obtain ⟨left,later⟩ := wait (k:=256) s.field rail
  exact ⟨left.replace (Nat.le_refl _) (live m r), later⟩

theorem State.zero (s : State x a m r 0) :
    Has (run x 3072) (a+3072) 14 (stopped m (leave m r)) := by
  obtain ⟨left,last⟩ := wait (k:=214) (u:=finish) s.field s.rail
  have data := packed (u:=finish) last.ready.tape
      (show Has _ _ 16 (trit.state 1) from last.ready.reg)
  have whole : Has (run x (12*214)) (a+↑(12*214)) 789 (endData m r) :=
    left.append (last.guarded.append data)
  have ok := exit_ok m r
  have after := (chunk_sound whole 168 (by omega)).replace ok.1 ok.2
  rw [← run_add,Int.add_assoc] at after
  exact after

/-- Both modes expose the same four data sites and the same stop bit. -/
def Read (x : Row) (a : Int) (r : Data) (stop : Bool) :=
  Has x a 4 r.val ∧ x (a+13) = stop

theorem State.read (s : State x a m r h) : Read x a r false := by
  have off : ∀ mode d, (machine mode d).testBit 13 = false := by decide +kernel
  exact ⟨(Has.split (n:=4) (m:=123) s.field).1,
    (s.field 13 (by decide)).symm.trans (off m r)⟩

private theorem read_stopped (s : Has x a 14 (stopped m r)) : Read x a r true := by
  have on : ∀ mode d, (stopped mode d).testBit 13 = true := by decide +kernel
  exact ⟨(Has.split (n:=4) (m:=10) s).1, (s 13 (by decide)).symm.trans (on m r)⟩

def iterate (m : Bool) (r : Data) : Nat → Data
  | 0 => r
  | i+1 => body m (iterate m r i)

def ticks (i : Nat) := 3072*i

/-- Each positive step lowers the count by one and reestablishes
the entire encoding, including the current physical register. -/
theorem State.at_step (s : State x a m r h) (i : Nat) (hi : i ≤ h) :
    State (run x (ticks i)) (a+↑(ticks i)) m (iterate m r i) (h-i) := by
  induction i with
  | zero => simpa [ticks,run,iterate]
  | succ i ih =>
    have old := ih (by omega)
    rw [show h-i = h-(i+1)+1 by omega] at old
    rw [show ticks (i+1) = ticks i+3072 by unfold ticks; omega,
      run_add,Int.natCast_add,← Int.add_assoc,iterate]
    exact old.positive

theorem State.stop (s : State x a m r h) :
    Read (run x (ticks (h+1))) (a+↑(ticks (h+1))) (leave m (iterate m r h)) true := by
  have last := s.at_step h (Nat.le_refl _)
  rw [Nat.sub_self] at last
  rw [show ticks (h+1) = ticks h+3072 by unfold ticks; omega,
    run_add,Int.natCast_add,← Int.add_assoc]
  exact read_stopped last.zero

/-- In the moving frame, the raw register is at sites 0 through 3. -/
def encode (m : Bool) (r : Data) (h : Nat) : Row :=
  seed 127 (fun i => if i < 0 then false else (machine m r).testBit i.toNat) 1 (program h)

theorem start (m : Bool) (r : Data) (h : Nat) : State (encode m r h) 0 m r h := by
  refine ⟨?_,prepared _ _ _ _⟩
  intro i hi
  rw [encode,seed,if_pos (by omega),if_neg (by omega),Int.zero_add]
  simp

theorem size (h : Nat) : cells (program h) = 4886+5120*h := by
  have z := (Square.append (List.replicate (214+256*h) pad) finish 1).2.2
  rw [(ZeroTest.waits _).2.2,show cells finish = 606 by decide +kernel] at z
  unfold program
  omega

theorem finite (m : Bool) (r : Data) (h : Nat) :
    (∀ i < 0, encode m r h i = false) ∧
    ∀ i ≥ (5069:Int)+5120*↑h, encode m r h i = false := by
  constructor
  · intro i hi
    rw [encode,seed,if_pos (by omega),if_pos hi]
  · intro i hi
    unfold encode
    apply blank
    rw [size]
    omega

theorem trajectory (m : Bool) (r : Data) (h : Nat) :
    (∀ i ≤ h, Read (run (encode m r h) (ticks i)) (↑(ticks i)) (iterate m r i) false) ∧
    Read (run (encode m r h) (ticks (h+1))) (↑(ticks (h+1)))
      (leave m (iterate m r h)) true := by
  constructor
  · intro i hi
    simpa using ((start m r h).at_step i hi).read
  · simpa using (start m r h).stop

/-! A weighted program may set the number of iterations. Its commands need
not all be padding and the controller does not depend on the answer. -/

private theorem take_program {q : Weighted.Q} {u v : List Op}
    (s : Supply x a q (u++v)) :
    Supply (run x (12*beats u q)) (a+↑(12*beats u q)) (Square.finish u q) v := by
  induction u generalizing x a q with
  | nil => simpa [beats,run,Square.finish]
  | cons c u ih =>
    rw [List.cons_append] at s
    rw [Square.finish,beats,Nat.mul_add,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih s.next.2

private theorem safe_prefix {q : Weighted.Q} {u v : List Op}
    (s : Supply x a q (u++v)) (k : Nat) (hk : k ≤ beats u q) :
    Has (run x (12*k)) (a+↑(12*k)) 40 guard := by
  apply s.complete.1
  have le : beats u q ≤ beats (u++v) q := by
    clear s hk
    induction u generalizing q with
    | nil => simp [beats]
    | cons c u ih =>
      rw [List.cons_append,beats,beats]
      exact Nat.add_le_add_left ih _
  exact Nat.le_trans hk le

private theorem drive {w : Nat} {k : Nat}
    (start : Has x a 127 w)
    (safe : ∀ i < k, Has (run x (12*i)) (a+↑(12*i)+127) 40 guard) :
    Has (run x (12*k)) (a+↑(12*k)) 127 (advance w k) := by
  induction k generalizing a x w with
  | zero => simpa [run,advance]
  | succ k ih =>
    have fields := safe 0 (by omega)
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero] at fields
    have next : Has (run x 12) (a+12) 127 (beat w) := by
      have z := (start.append fields).after (m:=127) 12 (by decide)
      intro i hi
      rw [beat,Nat.testBit_and,show (ones 127).testBit i = true by simp [hi],Bool.and_true]
      exact z i hi
    rw [advance_next,show 12*(k+1) = 12+12*k by omega,run_add,Int.natCast_add,
      ← Int.add_assoc]
    apply ih next
    intro i hi
    rw [← run_add,show a+12+↑(12*i) = a+↑(12*(i+1)) by omega,show 12+12*i = 12*(i+1) by omega]
    exact safe _ (by omega)

private theorem driven {k i : Nat}
    (start : Has (run x (ticks i)) (a+↑(ticks i)) 127 (machine m r))
    (safe : ∀ l ≤ 214+256*h, Has (run x (12*l)) (a+127+↑(12*l)) 40 guard)
    (bound : 256*i+k ≤ 214+256*h) :
    Has (run x (ticks i+12*k)) (a+↑(ticks i+12*k)) 127 (advance (machine m r) k) := by
  rw [run_add,Int.natCast_add,← Int.add_assoc]
  apply drive start
  intro j hj
  rw [← run_add,show ticks i+12*j = 12*(256*i+j) by unfold ticks; omega,
    show a+↑(ticks i)+↑(12*j)+127 = a+127+↑(12*(256*i+j)) by unfold ticks; omega]
  exact safe _ (by omega)

private theorem driven_stages
    (start : Has x a 127 (machine m r))
    (safe : ∀ l ≤ 214+256*h, Has (run x (12*l)) (a+127+↑(12*l)) 40 guard)
    (i : Nat) (hi : i ≤ h) :
    Has (run x (ticks i)) (a+↑(ticks i)) 127 (machine m (iterate m r i)) := by
  induction i with
  | zero => simpa [ticks,run,iterate]
  | succ i ih =>
    have next := driven (k:=256) (i:=i) (ih (by omega)) safe (by omega)
    rw [show ticks (i+1) = ticks i+12*256 by unfold ticks; omega,iterate]
    exact next.replace (Nat.le_refl _) (live m _)

theorem weighted_loop {u : List Op}
    (field : Has x a 127 (machine m r))
    (rail : Supply x (a+127) 1 (u++finish))
    (finalReg : Square.finish u 1 = 1)
    (time : beats u 1 = 214+256*h) :
    (∀ i ≤ h, Read (run x (ticks i)) (a+↑(ticks i)) (iterate m r i) false) ∧
    Read (run x (ticks (h+1))) (a+↑(ticks (h+1))) (leave m (iterate m r h)) true := by
  have safe := safe_prefix (u:=u) (v:=finish) rail
  rw [time] at safe
  have stages := driven_stages field safe
  constructor
  · intro i hi
    have d := stages i hi
    have off : ∀ mode data, (machine mode data).testBit 13 = false := by decide +kernel
    exact ⟨(Has.split (n:=4) (m:=123) d).1,(d 13 (by decide)).symm.trans (off _ _)⟩
  · have left := driven (k:=214) (stages h (Nat.le_refl _)) safe (by omega)
    have last := take_program (u:=u) (v:=finish) rail
    rw [time,finalReg,show 12*(214+256*h) = ticks h+12*214 by unfold ticks; omega,
      show a+127+↑(ticks h+12*214) = a+↑(ticks h+12*214)+127 by omega] at last
    have data := packed (u:=finish) last.ready.tape
        (show Has _ _ 16 (trit.state 1) from last.ready.reg)
    have whole : Has (run x (ticks h+12*214)) (a+↑(ticks h+12*214)) 789
        (endData m (iterate m r h)) := left.append (last.guarded.append data)
    have ok := exit_ok m (iterate m r h)
    have after := (chunk_sound whole 168 (by omega)).replace ok.1 ok.2
    rw [← run_add,Int.add_assoc,← Int.natCast_add,
       show ticks h+12*214+3*168 = ticks (h+1) by unfold ticks; omega] at after
    exact read_stopped after

/-- This compilation copies the supplied weighted program and inserts
a fixed word. It uses no count and no input-dependent clock phase. -/
def driver (u : List Op) := ZeroTest.copies u 256 ++ List.replicate 214 pad

def programmed (m : Bool) (r : Data) (u : List Op) : Row :=
  seed 127 (fun i => if i < 0 then false else (machine m r).testBit i.toNat)
    1 (driver u ++ finish)

private theorem holds (k : Nat) :
    Square.finish (List.replicate k pad) 1 = 1 ∧
    Square.duration (List.replicate k pad) 1 = 12*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ,Square.finish,Square.duration,
      show Weighted.act pad 1 = 1 by rfl,show Weighted.units pad 1 = 1 by rfl]
    rw [ih.1,ih.2]
    exact ⟨rfl,by omega⟩

variable {u : List Op} {n : Nat}

private theorem driver_ok (e : Square.Effect u 1 1 n (↑h)) :
    Square.finish (driver u) 1 = 1 ∧
    beats (driver u) 1 = 214+256*(18*n+h) ∧
    cells (driver u ++ finish) = 4886+83456*n := by
  have z := ZeroTest.repeated e 256
  have dur := z.time
  obtain ⟨f,t,c⟩ := Square.append (ZeroTest.copies u 256) (List.replicate 214 pad) 1
  rw [z.state,(holds 214).1] at f
  rw [z.state,(holds 214).2,CountRail.ticks] at t
  rw [z.width,(ZeroTest.waits 214).2.2] at c
  have count := (Square.append (driver u) finish 1).2.2
  rw [show cells finish = 606 by decide +kernel] at count
  unfold driver at count ⊢
  exact ⟨f,by omega,by omega⟩

theorem programmed_finite (m : Bool) (r : Data) (e : Square.Effect u 1 1 n (↑h)) :
    (∀ i < 0, programmed m r u i = false) ∧
    ∀ i ≥ (5069:Int)+83456*↑n, programmed m r u i = false := by
  constructor
  · intro i hi
    rw [programmed,seed,if_pos (by omega),if_pos hi]
  · intro i hi
    unfold programmed
    apply blank
    rw [(driver_ok e).2.2]
    omega

private theorem period_two (m : Bool) (r : Data) (k i : Nat) :
    iterate m r (2*k+i) = iterate m r i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+i = (2*k+i)+1+1 by omega,iterate,iterate,ih]
    cases m with
    | false => exact (truth _).2.2
    | true => rfl

def scheduled (n i : Nat) := ticks (18*n+i)

/-- An unbounded nonnegative displacement is the loop count. The
length-dependent warm-up takes an even number of steps, so it leaves
all four raw data bits unchanged at the first scheduled sample. -/
theorem by_effect (m : Bool) (r : Data) (e : Square.Effect u 1 1 n (↑h)) :
    (∀ i ≤ h, Read (run (programmed m r u) (scheduled n i)) (↑(scheduled n i))
      (iterate m r i) false) ∧
    Read (run (programmed m r u) (scheduled n (h+1))) (↑(scheduled n (h+1)))
      (leave m (iterate m r h)) true := by
  have field : Has (programmed m r u) 0 127 (machine m r) := by
    intro i hi
    rw [programmed,seed,if_pos (by omega),if_neg (by omega),Int.zero_add]
    simp
  have rail : Supply (programmed m r u) (0+127) 1 (driver u ++ finish) :=
    prepared _ _ _ _
  obtain ⟨f,t,_⟩ := driver_ok e
  obtain ⟨running,last⟩ := weighted_loop field rail f t
  have warm (i : Nat) : iterate m r (18*n+i) = iterate m r i := by
    rw [show 18*n = 2*(9*n) by omega,period_two]
  constructor
  · intro i hi
    have state := running (18*n+i) (by omega)
    rwa [warm,Int.zero_add] at state
  · rwa [warm,Int.zero_add, Nat.add_assoc] at last

/-- No sign promise is needed for the square compiler. The number
of iterations after the warm-up is the squared signed count. -/
theorem squared (m : Bool) (r : Data) (w : List Balance.Sign) :
    let n := Square.packets w.length
    let h := Square.score w
    let x := programmed m r (Square.program w)
    (∀ i ≤ h, Read (run x (scheduled n i)) (↑(scheduled n i)) (iterate m r i) false) ∧
    Read (run x (scheduled n (h+1))) (↑(scheduled n (h+1)))
      (leave m (iterate m r h)) true :=
  by_effect m r (Square.program_effect w)

/-- If the two possible outputs are live countdowns with distinct counts
but the same alignment, the first differing input must be able to reach
the stop site. The counts need not be known and the modes may differ. -/
theorem feedback_bound {y : Row} {c : Int} {t : Nat} {m' : Bool} {r' : Data} {h' : Nat}
    (same : ∀ i ≥ c, x i = y i)
    (left : State (run x t) a m r h)
    (right : State (run y t) a m' r' h') (different : h ≠ h') :
    a+13 < c+↑t := by
  apply Int.lt_of_not_ge
  intro far
  have eq (i : Nat) :
      run (run x t) (ticks i) (a+↑(ticks i)+13) =
        run (run y t) (ticks i) (a+↑(ticks i)+13) := by
    rw [← run_add,← run_add]
    exact light_cone (fun j lo _ => same j (by omega))
  rcases Nat.lt_or_gt_of_ne different with lt|gt
  · have z := eq (h+1)
    rw [left.stop.2,(right.at_step (h+1) lt).read.2] at z
    contradiction
  · have z := eq (h'+1)
    rw [right.stop.2,(left.at_step (h'+1) gt).read.2] at z
    contradiction

/-- In particular, register-dependent increments cannot reuse the exact
same alignment in this moving frame. Only the four data cells and the
region to their left may differ in the input. -/
theorem no_aligned_feedback {y : Row} {t : Nat} {m' : Bool} {r' : Data} {h' : Nat}
    (same : ∀ i ≥ a+4, x i = y i)
    (left : State (run x t) (a+↑t) m r h)
    (right : State (run y t) (a+↑t) m' r' h') :
    h = h' := by
  by_cases ne : h = h'
  · exact ne
  have impossible := feedback_bound same left right ne
  omega

theorem State.unique_count {m' : Bool} {r' : Data} {h' : Nat}
    (s : State x a m r h) (s' : State x a m' r' h') : h = h' := by
  by_cases ne : h = h'
  · exact ne
  have impossible := feedback_bound (x:=x) (y:=x) (t:=0) (a:=a) (c:=a)
    (fun _ _ => rfl) s s' ne
  omega

theorem State.no_increment {m' : Bool} {r' : Data} {h' : Nat}
    (s : State x a m r h) (i : Nat) (hi : i ≤ h)
    (s' : State (run x (ticks i)) (a+↑(ticks i)) m' r' h') :
    h' = h-i :=
  s'.unique_count (s.at_step i hi)

/-- The next argument also rules out moving the counter within a
single step's light cone to obtain an increment. A live controller
cannot occur inside the fixed prefix of a longer unary tape. -/
private def bank := List.replicate 300 pad ++ finish

private def front (m : Bool) :=
  join 1 123 (controller m) (join 1 40 guard (strip bank 0))

private theorem right_part {u v : List Op}
    (t : Channel.Tape x (a+↑(cells (u++v))) ((u++v).map token)) :
    Channel.Tape x (a+↑(cells v)) (v.map token) := by
  induction u with
  | nil => exact t
  | cons c u ih =>
    rw [List.cons_append,cells,Int.natCast_add,List.map_cons,Channel.Tape,
      show (token c).len = width c by rfl,
      show a+(↑(width c)+↑(cells (u++v)))-↑(width c) = a+↑(cells (u++v)) by omega] at t
    exact ih t.2

private theorem State.controller_read (s : State x a m r h) :
    Has x (a+4) 123 (controller m) :=
  (Has.split (n:=4) (m:=123) s.field).2

private theorem State.front_read (s : State x a m r h) (pos : 0 < h) :
    Has x (a+4) 6769 (front m) := by
  have t := s.rail.ready.tape
  rw [program,show 214+256*h = (214+256*h-300)+300 by omega,replicate_plus,
    List.append_assoc] at t
  have right := right_part (u:=List.replicate (214+256*h-300) pad) (v:=bank) t
  have data := packed (u:=bank) (n:=0) (v:=0) right (fun _ hi => by omega)
  have g := s.rail.guarded.append data
  rw [show a+127 = a+4+↑(123:Nat) by omega] at g
  exact s.controller_read.append g

/-- Mismatch bit i is set iff the length-k substring at i differs
from the designation v. All candidate shifts are checked in parallel. -/
private def mismatch (u v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mismatch u v k |||
      ((u >>> k) ^^^ (if v.testBit k then ones 6145 else 0))

private theorem exact_match {u v i k : Nat} (hi : i ≤ 6144)
    (same : ∀ j < k, u.testBit (i+j) = v.testBit j) :
    (mismatch u v k).testBit i = false := by
  induction k with
  | zero => simp [mismatch]
  | succ k ih =>
    rw [mismatch,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
      ih (fun j hj => same _ (by omega)),Nat.add_comm k i,same k (by omega)]
    cases h : v.testBit k <;> simp [h,show i < 6145 by omega]

private theorem unique : ∀ m m',
    agree 6144 (mismatch (front m) (controller m') 20 >>> 1) (ones 6144) = true :=
  by decide +kernel

theorem State.separated {b : Int} {h' : Nat} {m' : Bool} {r' : Data}
    (s : State x a m r h) (pos : 0 < h) (later : State x b m' r' h')
    (past : a < b) : a + 6144 < b := by
  apply Int.lt_of_not_ge
  intro bound
  let i := (b-a).toNat
  have lo : 1 ≤ i := by unfold i; omega
  have hi : i ≤ 6144 := by unfold i; omega
  have same (j : Nat) (hj : j < 20) :
      (front m).testBit (i+j) = (controller m').testBit j := by
    rw [s.front_read pos _ (by omega),later.controller_read _ (by omega)]
    congr 1
    unfold i
    omega
  have zero := exact_match hi same
  have eq := congrArg (fun n => Nat.testBit n (i-1)) (beq_iff_eq.mp (unique m m'))
  simp [Nat.testBit_and,Nat.testBit_shiftRight,show i-1 < 6144 by omega,
    show 1+(i-1) = i by omega,zero] at eq

/-- Starting with h+1, every positive countdown recognized anywhere
within 3072 sites of this register after 3072 ticks is the original
countdown lowered by one. This covers both Toffoli placements and
all initial and terminal data. It makes no claim about other codes. -/
theorem State.only_positive_successor {b : Int} {h' : Nat} {m' : Bool} {r' : Data}
    (s : State x a m r (h+1))
    (later : State (run x 3072) b m' r' h') (pos : 0 < h')
    (left : a-3072 ≤ b) (right : b ≤ a+3072) :
    b = a+3072 ∧ h' = h := by
  have aligned : b = a+3072 := by
    by_cases eq : b = a+3072
    · exact eq
    have := later.separated pos s.positive (by omega)
    omega
  subst b
  exact ⟨rfl,later.unique_count s.positive⟩

end Rule30.ToffoliCountdown

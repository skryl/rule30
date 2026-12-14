import Rule30.Channel
import Rule30.Displacement

/-!
A trit can be written into a 40-cell clock, acted on by a program of seven
different timed commands, and read back into a trit. The low bit of the
elapsed delay controls subsequent command durations inside Rule 30.
-/
namespace Rule30.PhaseLatch
open Channel Packet

def reg (b : Bool) : Word := ⟨16, trit.state (if b then 2 else 0)⟩
def clock (b : Bool) : Word :=
  ⟨40, if b then 0xef0cbaecb6 else 0xb0b0baecb6⟩

abbrev Command := Fin 7

def write : Token where
  len := 400
  data := 0x1c407101c43f1c40710fc7101c43f1c407101c43f1c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710
  phase := fun _ => 0
  safe := by decide +kernel

def read : Token where
  len := 340
  data := 0xfc7101c407101c43f1c43f1c43f1c43f1c43f1c43f1c43f1c407101c407101c407101c40710fc710fc710
  phase := fun _ => 1
  safe := by decide +kernel

def data : Command → Nat
  | 0 => -- hold
    0x1c407101c43f1c43f1c40710fc710fc710fc7101c43f1c43f1c407101c43f1c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  | 1 => -- flip
    0xfc710fc7101c407101c43f1c43f1c43f1c43f1c43f1c43f1c407101c43f1c43f1c43f1c43f1c43f1c40710fc710fc7101c43f1c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  | 2 => -- clear
    0xfc710fc710fc710fc7101c407101c43f1c43f1c43f1c43f1c43f1c43f1c43f1c43f1c40710fc710fc7101c43f1c43f1c407101c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  | 3 => -- set
    0xfc710fc710fc710fc710fc710fc710fc710fc7101c407101c43f1c43f1c43f1c407101c43f1c407101c43f1c43f1c43f1c43f1c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  | 4 => -- add_if_odd
    0xfc710fc710fc710fc710fc710fc710fc710fc710fc710fc7101c407101c43f1c43f1c43f1c43f1c43f1c43f1c43f1c40710fc710fc710fc710fc7101c43f1c407101c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710
  | 5 => -- add_if_even
    0xfc710fc710fc710fc710fc710fc710fc710fc7101c407101c43f1c43f1c40710fc710fc710fc7101c43f1c43f1c43f1c43f1c43f1c43f1c43f1c407101c43f1c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  | 6 => -- subtract
    0xfc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710

def token (c : Command) : Token where
  len := 760
  data := data c
  phase := fun _ => if c = 0 then 0 else 2
  safe := by decide +revert +kernel

def delta (c : Command) (b : Bool) : Int := match c with
  | 0 => 0
  | 1 => 1
  | 2 => if b then 1 else 0
  | 3 => if b then 0 else 1
  | 4 => if b then 2 else 0
  | 5 => if b then 0 else 2
  | 6 => -4

def units (c : Command) (b : Bool) := (42+delta c b).toNat
def toggle (b : Bool) (h : Int) := b ^^ decide (h%2 = 1)
def step (c : Command) (b : Bool) := toggle b (delta c b)

theorem write_ok : ∀ b, Fits write (reg b) (clock b) 22 := by decide +kernel
theorem read_ok : ∀ b, Fits read (clock b) (reg b) 20 := by decide +kernel
theorem flip_ok : ∀ b, Fits spacer (clock b) (clock (!b)) 1 := by decide +kernel
theorem hold_ok : ∀ b, Fits spacer (reg b) (reg b) 1 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem all_steps : ∀ c b, Fits (token c) (clock b) (clock (step c b)) (units c b) := by
  decide +kernel

theorem tap (b : Bool) :
    (clock b).data.testBit 26 = b ∧ (reg b).data.testBit 1 = b := by
  decide +revert +kernel

theorem by_parity (b : Bool) : step 4 b = b ∧ step 5 b = b ∧
    units 4 b = (if b then 44 else 42) ∧ units 5 b = (if b then 42 else 44) := by
  decide +revert +kernel

def delay (b : Bool) : List Command → Int
  | [] => 0
  | c::cs => delta c b + delay (step c b) cs

def elapsed (b : Bool) : List Command → Nat
  | [] => 0
  | c::cs => 12*units c b + elapsed (step c b) cs

theorem toggle_add (b : Bool) (a d : Int) :
    toggle b (a+d) = toggle (toggle b a) d := by
  have parity : decide ((a+d)%2 = 1) = (decide (a%2 = 1) ^^ decide (d%2 = 1)) := by
    by_cases x : a%2 = 1 <;> by_cases y : d%2 = 1 <;> simp [x,y] <;> omega
  rw [toggle,toggle,toggle,parity,Bool.xor_assoc]

theorem delay_bounds (b : Bool) (cs : List Command) :
    -4*(cs.length:Int) ≤ delay b cs ∧ delay b cs ≤ 2*↑cs.length ∧
    (elapsed b cs : Int) = 504*↑cs.length + 12*delay b cs := by
  have op : ∀ c b, -4 ≤ delta c b ∧ delta c b ≤ 2 ∧
      (units c b : Int) = 42 + delta c b := by decide +kernel
  induction cs generalizing b with
  | nil => simp [delay,elapsed]
  | cons c cs ih =>
    have := op c b
    have prev := ih (step c b)
    rw [delay,elapsed,List.length_cons,Int.natCast_add]
    omega

theorem program (b : Bool) (cs : List Command) :
    Pass (cs.map token) (clock b) (clock (toggle b (delay b cs))) (elapsed b cs) := by
  induction cs generalizing b with
  | nil =>
    have e : toggle b 0 = b := by cases b <;> decide
    rw [List.map_nil,delay,e]
    exact Pass.nil
  | cons c cs ih =>
    rw [delay,toggle_add,elapsed,List.map_cons]
    exact (all_steps c b).pass.comp (ih (step c b))

def block (cs : List Command) := write :: cs.map token ++ [read]

theorem width (cs : List Command) : span (cs.map token) = 760*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,span,ih,List.length_cons,show (token c).len = 760 by rfl]
    omega

theorem block_width (cs : List Command) : span (block cs) = 740+760*cs.length := by
  unfold block
  rw [span_append,span,width]
  change 400 + 760*cs.length + (340+0) = _
  omega

theorem transfer (b : Bool) (cs : List Command) :
    Pass (block cs) (reg b) (reg (toggle b (delay b cs))) (504+elapsed b cs) := by
  rw [show 504+elapsed b cs = 12*22+elapsed b cs+12*20 by omega]
  exact ((write_ok b).pass.comp (program b cs)).comp (read_ok _).pass

/-- Every prefix of the program has a directly visible parity bit. -/
theorem checkpoint {x : Row} {j : Int} {b : Bool} (u v : List Command)
    {tail : List Token} (h : Ready x j (reg b) (block (u++v) ++ tail)) :
    let t := 264+elapsed b u
    let pos := j+↑t-400-760*↑u.length
    Ready (run x t) pos (clock (toggle b (delay b u))) (v.map token ++ read :: tail) ∧
      run x t (pos+26) = toggle b (delay b u) := by
  dsimp only
  rw [block, List.map_append] at h
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h
  have start := h.next (write_ok b)
  have r := (program b u).run start
  rw [← run_add,width,show write.len = 400 by rfl,show j+↑(12*22 : Nat)-↑(400:Nat)+↑(elapsed b u)-↑(760*u.length) =
      j+↑(264+elapsed b u)-400-760*↑u.length by omega] at r
  exact ⟨r,(r.reg 26 (by change 26 < 40; decide)).symm.trans (tap _).1⟩

theorem wait (b : Bool) (n : Nat) :
    Pass (List.replicate n spacer) (reg b) (reg b) (12*n) := by
  induction n with
  | zero => exact Pass.nil
  | succ n ih =>
    rw [List.replicate_succ,Nat.mul_succ,Nat.add_comm]
    exact (hold_ok b).pass.comp ih

theorem wait_width (n : Nat) : span (List.replicate n spacer) = 20*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,span,ih,show spacer.len = 20 by rfl]
    omega

def start (n : Nat) : Int := 272*↑n+236
def finish (n : Nat) : Nat := 528*n+504
def seed (b : Bool) (cs : List Command) := initial (start cs.length) (reg b) (block cs)

/-- Whatever the data-dependent clock chosen by the program, at one
length-only time the trit is restored, with the signed delay as position. -/
theorem displacement_more (b : Bool) (cs : List Command) (r : Nat) :
    Ready (run (seed b cs) (finish cs.length)) (20*delay b cs)
      (reg (toggle b (delay b cs))) (List.replicate r spacer) := by
  let n := (2*(cs.length:Int)-delay b cs).toNat
  have h := Channel.initialized (start cs.length) (reg b) (block cs) (n+r)
  rw [← List.replicate_append_replicate,← List.append_assoc] at h
  have p := ((transfer b cs).comp (wait _ n)).run h
  have bound := delay_bounds b cs
  rw [span_append,block_width,wait_width,start] at p
  rw [show 504+elapsed b cs+12*n = finish cs.length by unfold n finish; omega] at p
  rw [show 272*(cs.length:Int)+236+↑(finish cs.length)-↑(740+760*cs.length+20*n) =
    20*delay b cs by unfold finish n; omega] at p
  exact p

theorem displacement (b : Bool) (cs : List Command) :
    Ready (run (seed b cs) (finish cs.length)) (20*delay b cs)
      (reg (toggle b (delay b cs))) [] :=
  displacement_more b cs 0

theorem read_bit (b : Bool) (cs : List Command) :
    run (seed b cs) (finish cs.length) (20*delay b cs+1) = toggle b (delay b cs) :=
  ((displacement b cs).reg 1 (by change 1 < 16; decide)).symm.trans (tap _).2

/-- A second write can consume the restored trit without any external reset. -/
theorem chain (b : Bool) (u v : List Command) :
    let next := toggle b (delay b u)
    Pass (block u ++ block v) (reg b)
      (reg (toggle b (delay b u + delay next v)))
      (504+elapsed b u+(504+elapsed next v)) := by
  dsimp only
  rw [toggle_add]
  exact (transfer b u).comp (transfer _ v)


private theorem last_tile {x : Row} {j : Int} {k : Nat}
    (h : Tape x j (List.replicate (k+1) spacer)) :
    Has x (j-20*(↑k+1)) 20 spacer.data := by
  induction k generalizing j with
  | zero =>
    rw [List.replicate_succ,Tape] at h
    simpa only [Int.natCast_zero, Int.zero_add, Int.mul_one,show spacer.len = 20 by rfl] using h.1
  | succ k ih =>
    rw [List.replicate_succ,Tape] at h
    have prev := ih h.2
    rwa [show j-↑spacer.len-20*(↑k+1) = j-20*(↑(k+1)+1) by
      rw [show spacer.len = 20 by rfl]; omega] at prev

def asTrit (b : Bool) : Weighted.Q := if b then 2 else 0

theorem trit_ready (b : Bool) (cs : List Command) :
    Weighted.Ready (run (seed b cs) (finish cs.length)) (20*delay b cs)
      (asTrit (toggle b (delay b cs))) [] := by
  constructor
  · intro k
    exact last_tile (displacement_more b cs (k+1)).tape
  · exact (displacement b cs).reg

def decode (x : Row) (n : Nat) : Bool × Int :=
  let i := Weighted.scan x (-80*↑n) (16+120*n)
  (decide (i%20 = 1), ↑(i/20)-4*(n:Int))

private theorem exact_phase (b : Bool) :
    Weighted.phase (asTrit b) < 16 ∧ (decide (Weighted.phase (asTrit b) = 1)) = b := by
  cases b <;> decide

theorem readout (b : Bool) (cs : List Command) :
    decode (run (seed b cs) (finish cs.length)) cs.length =
      (toggle b (delay b cs),delay b cs) := by
  let d := (4*(cs.length:Int)+delay b cs).toNat
  have bound := delay_bounds b cs
  have hd : (d:Int) = 4*(cs.length:Int)+delay b cs := by unfold d; omega
  have loc := trit_ready b cs
  rw [show 20*delay b cs = -80*↑cs.length+20*↑d by omega] at loc
  have gap := loc.locate (n:=16+120*cs.length) (by omega)
  let value := toggle b (delay b cs)
  obtain ⟨size,correct⟩ := exact_phase value
  unfold decode
  rw [gap]
  dsimp only
  rw [show (20*d+Weighted.phase (asTrit value))%20 = Weighted.phase (asTrit value)
      by omega,correct]
  congr 1
  unfold value at size
  omega

end Rule30.PhaseLatch

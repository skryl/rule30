import Rule30.CountRail
import Rule30.Odometer
import Rule30.Front
import Rule30.Locality

/-!
An infinite register on the ordinary Rule 30 line. A single flipped
cell in the periodic B background launches a trit every 384 ticks.
At launch k > 0, the first departure from the padding is at tap i
exactly when k is an odd multiple of 2^i. The moving trit reaches this
departure, whose value controls a different cell one tick after a
specified read. No precision or stopping time is fixed in the seed.
-/
namespace Rule30.Ruler
open Packet
open Weighted (Ready Tape Q pad code)

def frame (x : Row) (t : Nat) : Row := fun j => run x t (j+↑t)

theorem origin (x : Row) : frame x 0 = x := by
  funext j
  simp [frame,run]

theorem add (x : Row) (t u : Nat) : frame x (t+u) = frame (frame x t) u := by
  have shifted (v : Nat) (j : Int) : run x (t+v) (j+↑t) = run (frame x t) v j := by
    induction v generalizing j with
    | zero => rfl
    | succ v ih =>
      rw [← Nat.add_assoc,run,run,step,step,
        show j+↑t-1 = j-1+↑t by omega,show j+↑t+1 = j+1+↑t by omega,ih,ih,ih]
  funext j
  rw [frame,frame,show j+↑(t+u) = j+↑u+↑t by omega,shifted]

theorem same {x y : Row} {a : Int} (h : ∀ j ≥ a, x j = y j) (t : Nat) :
    ∀ j ≥ a, frame x t j = frame y t j :=
  fun _ _ => light_cone (fun k lo _ => h k (by omega))

theorem front {x y : Row} {j : Int} (h : Rightmost x y j) (t : Nat) :
    Rightmost (frame x t) (frame y t) j :=
  ⟨(h.after t).1,fun i hi => (h.after t).2 (i+(t:Int)) (by omega)⟩

theorem advance {x : Row} {a : Int} {q : Q} (h : Ready x a q []) (n : Nat) :
    Ready (run x (12*n)) (a+↑(12*n)-20*↑n) q [] := by
  induction n with
  | zero => simpa [run]
  | succ n ih =>
    have next := ih.pad_extra.next
    rw [show Weighted.units pad q = 1 by rfl,show Weighted.width pad = 20 by rfl,
      show Weighted.act pad q = q by rfl,← run_add] at next
    rw [show 12*(n+1) = 12*n+12*1 by omega,
      show a+↑(12*n+12*1)-20*↑(n+1)=a+↑(12*n)-20*↑n+↑(12*1:Nat)-↑(20:Nat) by omega]
    exact next

/-- b=true selects trit 1, b=false trit 2. -/
def pulse (b : Bool) : Q := if b then 1 else 2

/-- A program can run between the recurrence of its input and the
departure of its output pulse. Both times count 12-tick beats. -/
structure Engine where
  x : Row
  period : Nat
  delay : Nat
  flag : Bool
  fast : delay < period
  reset : ∀ j ≥ 0, frame x (12*period) j = x j
  left : Tape x 0 []
  launch : Ready (run x (12*delay)) (↑(12*delay)) (pulse flag) []

def site (d : Nat) : Int := -1-↑d

namespace Engine
variable (e : Engine)

def spacing (i : Nat) := 12*(e.period*2^i)
def available (i : Nat) := e.period*2^i-e.delay

theorem enough (i : Nat) : 0 < e.available i := by
  have := e.fast
  have bound : e.period ≤ e.period*2^i := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  unfold available
  omega

theorem budget (i : Nat) : e.spacing i = 12*e.delay+12*e.available i := by
  have := e.enough i
  unfold spacing available at *
  omega

theorem beyond (i : Nat) : ∀ j ≥ 0, frame e.x (e.spacing i) j = e.x j := by
  induction i with
  | zero => simpa [spacing] using e.reset
  | succ i ih =>
    rw [spacing,Nat.pow_succ,← Nat.mul_assoc e.period,Nat.mul_two,Nat.mul_add,add]
    intro j hj
    exact (same ih (e.spacing i) j hj).trans (ih _ hj)

theorem launched (n : Nat) :
    Ready (run e.x (12*e.delay+12*n)) (↑(12*e.delay+12*n)-20*↑n) (pulse e.flag) [] := by
  rw [run_add,Int.natCast_add]
  exact advance e.launch n

def bound (i : Nat) := 20*e.available i-15

theorem difference (i : Nat) : frame e.x (e.spacing i) (site (e.bound i)) ≠
    e.x (site (e.bound i)) := by
  let n := e.available i
  have pos : 0 < n := e.enough i
  have mismatch : ∀ b, (trit.state (pulse b)).testBit 14 ≠ (code pad).testBit 14 :=
    by decide +kernel
  have h := e.launched n
  apply mt _ (mismatch e.flag)
  intro eq
  rw [h.reg 14 (by decide),e.left (n-1) 14 (by decide)]
  rw [frame,e.budget,site,bound] at eq
  dsimp [n] at *
  rw [show ↑(12*e.delay+12*e.available i)-(20:Int)*↑(e.available i)+14 =
          -1-↑(20*e.available i-15)+↑(12*e.delay+12*e.available i) by omega,
      show (0:Int)-20*(↑(e.available i-1)+1)+14 = -1-↑(20*e.available i-15) by omega]
  exact eq

def changed (i d : Nat) : Bool := frame e.x (e.spacing i) (site d) ^^ e.x (site d)

def tap (i : Nat) := Odometer.first (e.changed i) (e.bound i)

theorem bounded (i : Nat) : e.tap i ≤ e.bound i := (Odometer.first_spec ..).1

theorem edge (i : Nat) :
    Rightmost (frame e.x (e.spacing i)) e.x (site (e.tap i)) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (e.changed i) (e.bound i)
  constructor
  · intro eq
    have sameAt : e.changed i (e.tap i) = false := by simp [changed,eq]
    rw [show e.tap i = e.bound i from last sameAt] at eq
    exact e.difference i eq
  · intro j hj
    by_cases pos : 0 ≤ j
    · exact e.beyond i j pos
    have p := prior (-1-j).toNat (by unfold tap site at hj; omega)
    simpa [changed,Odometer.blank,show site (-1-j).toNat = j by unfold site; omega] using p

/-- Shift by one digit period. At every later observation, the entire
right part still agrees and the selected bit still differs. -/
theorem shift (i t : Nat) : Rightmost (frame e.x (e.spacing i+t)) (frame e.x t)
    (site (e.tap i)) := by
  rw [add]
  exact front (e.edge i) t

theorem grows (i : Nat) : e.tap i < e.tap (i+1) := by
  have double : e.spacing (i+1) = e.spacing i + e.spacing i := by
    unfold spacing
    rw [Nat.pow_succ,← Nat.mul_assoc e.period,Nat.mul_two,Nat.mul_add]
  have a := e.edge i
  have b := e.shift i (e.spacing i)
  have c := e.edge (i+1)
  rw [double] at c
  by_cases lt : e.tap (i+1) < e.tap i
  · exact False.elim (c.1 ((b.2 _ (by unfold site; omega)).trans (a.2 _ (by unfold site; omega))))
  by_cases eq : e.tap (i+1) = e.tap i
  · rw [eq] at c
    exact False.elim ((show ∀ r s t : Bool, r ≠ s → s ≠ t → r = t by decide) _ _ _ b.1 a.1 |> c.1)
  omega

theorem distance (i : Nat) : i ≤ e.tap i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.lt_of_le_of_lt ih (e.grows i)

theorem intact (i m t : Nat) :
    ∀ j > site (e.tap i), frame e.x (e.spacing i*m+t) j = frame e.x t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (e.spacing i*m),Nat.add_assoc]
    exact fun j hj => ((e.shift i _).2 j hj).trans (ih j hj)

theorem parity (i m t : Nat) :
    frame e.x (e.spacing i*m+t) (site (e.tap i)) =
      (frame e.x t (site (e.tap i)) ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (e.spacing i*m),Nat.add_assoc]
    have flip := (e.shift i (e.spacing i*m+t)).1
    rw [ih] at flip
    have alt : decide ((m+1)%2=1) = !decide (m%2=1) := by
      exact Bool.eq_iff_iff.mpr (by simp; omega)
    rw [alt]
    exact (show ∀ a b c : Bool, a ≠ (b ^^ c) → a = (b ^^ !c) by decide) _ _ _ flip

def arrival (n : Nat) := 12*e.delay+12*n

/-- The outgoing trit reads complete B tiles until it reaches the
one containing the next activated tap. It can do this even if another
launch has already taken place. -/
theorem approach (i m n : Nat) (h : 20*n ≤ e.tap i) :
    Has (frame e.x (e.spacing i*m+e.arrival n)) (-20*↑n) 16 (trit.state (pulse e.flag)) := by
  intro j hj
  rw [e.intact i m _ _ (by unfold site; omega)]
  rw [(e.launched n).reg j hj,frame,arrival]
  congr 1
  omega

theorem wire (i m n : Nat) (h : 20*(n+1) ≤ e.tap i) :
    Has (frame e.x (e.spacing i*m+e.arrival n)) (-20*(↑n+1)) 20 (code pad) := by
  intro j hj
  rw [e.intact i m _ _ (by unfold site; omega)]
  have z := (e.launched n).tape 0 j hj
  rw [z,frame,arrival]
  congr 1
  omega

private def tile (b : Bool) := Plan.Packed.join 1 20 (code pad) (trit.state (pulse b))

private theorem block (n : Nat) :
    Has (run e.x (e.arrival n)) (↑(e.arrival n)-20*↑n-20) 36 (tile e.flag) := by
  have w : Has (run e.x (e.arrival n)) (↑(e.arrival n)-20*↑n-20) 20 (code pad) := by
    simpa [arrival] using (e.launched n).tape 0
  exact w.append (m:=16) (b:=trit.state (pulse e.flag)) (by
    rw [show ↑(e.arrival n)-(20:Int)*↑n-20+↑(20:Nat) = ↑(e.arrival n)-20*↑n by omega]
    exact (e.launched n).reg)

private theorem read (d j t : Nat) (h : 19-d%20+j+1+2*t ≤ 36) :
    frame e.x (e.arrival (d/20)+t) (site d+↑j) =
    (evolve (tile e.flag) t).testBit (19-d%20+j) := by
  have out := ((e.block (d/20)).after (m:=19-d%20+j+1) t h) (19-d%20+j) (by omega)
  rw [out,frame,run_add]
  congr 1
  unfold site
  omega

/-- At the end of the scan the differing bit is within the very next
twenty cells and the current trit is still intact. -/
theorem last (i m : Nat) :
    let d := e.tap i
    let n := d/20
    let y := frame e.x (e.spacing i*m + e.arrival n)
    Has y (-20*↑n) 16 (trit.state (pulse e.flag)) ∧
    (∀ k, 20*n ≤ k → k < d → y (site k) = (code pad).testBit (19-k%20)) ∧
    y (site d) = ((code pad).testBit (19-d%20) ^^ decide (m%2=1)) := by
  dsimp only
  have at0 (k : Nat) :
      frame e.x (e.arrival (k/20)) (site k) = (code pad).testBit (19-k%20) := by
    have z := (e.launched (k/20)).tape 0 (19-k%20) (by omega)
    rw [z,frame,arrival]
    congr 1
    unfold site
    omega
  refine ⟨e.approach _ _ _ (by omega),?_,?_⟩
  · intro k lo hi
    rw [e.intact i m _ _ (by unfold site; omega),show e.tap i/20 = k/20 by omega]
    exact at0 k
  · rw [e.parity,at0]

def rem20 (d : Nat) : Fin 20 := ⟨d%20,by omega⟩

/-- Offsets count leftward, starting with the last bit of a B tile. -/
def xorWait (r : Fin 20) :=
  [1,5,2,4,3,7,5,7,5,10,7,11,8,10,9,13,11,13,11,16][r.val]!

def gateWait (r : Fin 20) :=
  [1,5,7,4,8,7,5,10,9,10,7,11,13,10,14,13,11,16,15,16][r.val]!

private theorem xor_ok : ∀ b (r : Fin 20),
    19-r.val+0+1+2*xorWait r ≤ 36 ∧
    (evolve (tile b) (xorWait r)).testBit (19-r.val+0) = b := by decide +kernel

private theorem gate_ok : ∀ r : Fin 20,
    19-r.val+1+1+2*gateWait r ≤ 36 ∧
    (evolve (tile true) (gateWait r)).testBit (19-r.val+0) = true ∧
    (evolve (tile true) (gateWait r)).testBit (19-r.val+1) = false ∧
    xorWait r ≤ gateWait r ∧ gateWait r ≤ 16 ∧
    (r.val ≤ 5 → gateWait r ≤ 8) := by decide +kernel

def meet (d : Nat) := e.arrival (d/20) + xorWait (rem20 d)
def gate (d : Nat) := e.arrival (d/20) + gateWait (rem20 d)

theorem before (i : Nat) :
    e.meet (e.tap i) ≤ e.gate (e.tap i) ∧ e.gate (e.tap i)+1 < e.spacing i := by
  obtain ⟨_,_,_,le,hi,small⟩ := gate_ok (rem20 (e.tap i))
  have bnd := e.bounded i
  have pos := e.enough i
  change e.tap i%20 ≤ 5 → _ at small
  unfold bound at bnd
  rw [e.budget]
  unfold meet gate arrival
  omega

/-- The actual digit at the selected address controls the value in a
joint read with the program's trit. The timing table is common to both
trits and all addresses. -/
theorem xor_read (i m : Nat) :
    frame e.x (e.spacing i*m + e.meet (e.tap i)) (site (e.tap i)) =
      (e.flag ^^ decide (m%2=1)) := by
  obtain ⟨len,out⟩ := xor_ok e.flag (rem20 (e.tap i))
  have z := e.read (e.tap i) 0 (xorWait (rem20 (e.tap i))) len
  rw [Int.natCast_zero,Int.add_zero] at z
  have z := z.trans out
  rw [e.parity,meet,z]

def tick (i m : Nat) := e.spacing i*m + e.gate (e.tap i)
def location (i m : Nat) := site (e.tap i)+↑(e.tick i m)

/-- The trit reads the complemented phase bit and clears the next
site. On the next tick that bit toggles a different moving-frame cell,
at the same physical site. -/
theorem fires (on : e.flag = true) (i m : Nat) :
    let t := e.tick i m
    let j := e.location i m
    let b := decide (m%2 = 0)
    run e.x t j = b ∧ run e.x t (j+1) = false ∧
    run e.x (t+1) j = (run e.x t (j-1) ^^ b) := by
  let r := rem20 (e.tap i)
  obtain ⟨len,one,zero,_⟩ := gate_ok r
  have low := e.read (e.tap i) 0 (gateWait r) (by
    change 19-r.val+0+1+2*gateWait r ≤ 36
    omega)
  have high := e.read (e.tap i) 1 (gateWait r) len
  rw [on,Int.natCast_zero,Int.add_zero] at low
  have low := low.trans one
  rw [on] at high
  have high := high.trans zero
  have v : frame e.x (e.tick i m) (site (e.tap i)) = decide (m%2=0) := by
    rw [tick,e.parity,gate,low]
    exact Bool.eq_iff_iff.mpr (by simp; omega)
  have w : frame e.x (e.tick i m) (site (e.tap i)+1) = false := by
    rw [tick,e.intact _ _ _ _ (by omega)]
    exact high
  dsimp only
  change run e.x (e.tick i m) (e.location i m) = decide (m%2=0) at v
  rw [frame,show site (e.tap i)+1+↑(e.tick i m) = e.location i m+1 by unfold location; omega] at w
  exact ⟨v,w,by rw [run,step,localRule,v,w,Bool.or_false]⟩

/-- Change just the site read by the gate. This changes the next
physical write and every later read of this digit. -/
theorem intervention (on : e.flag = true) (i m : Nat) :
    let t := e.tick i m
    let j := e.location i m
    let y := Channel.flipAt (run e.x t) j
    step y j ≠ run e.x (t+1) j ∧
    ∀ k, run y (e.spacing i*k) (e.location i (m+k)) ≠
      run e.x (e.tick i (m+k)) (e.location i (m+k)) := by
  dsimp only
  let j := e.location i m
  let t := e.tick i m
  let y := Channel.flipAt (run e.x t) j
  have eq : Rightmost y (run e.x t) j := by
    constructor
    · simp [y,Channel.flipAt]
    · intro a ha
      simp [y,Channel.flipAt,show a ≠ j by omega]
  constructor
  · have raw := (e.fires on i m).2.1
    change step y j ≠ step (run e.x t) j
    have prev : y (j-1) = run e.x t (j-1) := by
      simp [y,Channel.flipAt,show j-1 ≠ j by omega]
    have off : run e.x t (j+1) = false := raw
    simp only [step,localRule,prev,eq.2 (j+1) (by omega),off,Bool.or_false,
      ne_eq,Bool.xor_right_inj]
    exact eq.1
  · intro k
    have z := (eq.after (e.spacing i*k)).1
    rw [← run_add,show t+e.spacing i*k = e.tick i (m+k) by unfold t tick; rw [Nat.mul_add]; omega,
        show j+↑(e.spacing i*k) = e.location i (m+k) by unfold j location tick; rw [Nat.mul_add]; omega] at z
    exact z

end Engine

/-! A concrete source with one altered site on a fixed periodic row. -/

def background (j : Int) := (code pad).testBit (j%20).toNat
def seed := Channel.flipAt background 14

theorem periodic (j : Int) : background (j+20) = background j := by
  simp [background]

theorem patch : seed 14 ≠ background 14 ∧ ∀ j, j ≠ 14 → seed j = background j := by
  simp [seed,Channel.flipAt]

private theorem tile_at (k : Int) : Has background (20*k) 20 (code pad) := by
  intro i hi
  rw [background,show ((20*k+↑i)%20).toNat = i by omega]

private theorem guard_at (k : Int) : Has background (20*k) 40 CountRail.guard := by
  have right := tile_at (k+1)
  rw [show 20*(k+1)=20*k+↑(20:Nat) by omega] at right
  exact (tile_at k).append right

private theorem fixed : frame background 12 = background := by
  funext j
  let k := j/20
  have right := guard_at (k+1)
  rw [show 20*(k+1)=20*k+↑(20:Nat) by omega] at right
  have read := (tile_at k).append right
  have after := (read.after (m:=20) 12 (by decide)).replace
      (m:=20) (b:=code pad) (by decide) (by decide +kernel)
  have eq := after (j-20*k).toNat (by unfold k; omega)
  rw [tile_at k _ (by unfold k; omega),show 20*k+↑(j-20*k).toNat = j by unfold k; omega,
    show 20*k+↑(12:Nat)+↑(j-20*k).toNat = j+↑(12:Nat) by unfold k; omega] at eq
  exact eq.symm

theorem steady (n : Nat) : frame background (12*n) = background := by
  induction n with
  | zero => exact origin _
  | succ n ih => rw [Nat.mul_succ,add,ih,fixed]

theorem outside (n : Nat) (j : Int) (h : j < 14-↑(24*n) ∨ 14 < j) :
    frame seed (12*n) j = background j := by
  have eq : frame seed (12*n) j = frame background (12*n) j :=
    light_cone (fun k lo hi => patch.2 k (by omega))
  rwa [steady] at eq

private def initial := 0xf8710
private def beat (w : Nat) :=
  evolve (Plan.Packed.join 1 20 w CountRail.guard) 12 &&& Plan.Packed.ones 20
private def state : Nat → Nat
  | 0 => initial
  | k+1 => beat (state k)

private theorem first : Has seed 0 20 initial := by
  have ok : ∀ i : Fin 20, initial.testBit i.val = seed (0+↑i.val) := by decide +kernel
  exact fun i hi => ok ⟨i,hi⟩

private theorem follow (n : Nat) : Has (run seed (12*n)) (↑(12*n)) 20 (state n) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    have guard : Has (run seed (12*n)) (↑(12*n)+↑(20:Nat)) 40 CountRail.guard := by
      intro i hi
      rw [guard_at 1 i hi,← outside n _ (by omega)]
      unfold frame
      congr 1
      omega
    have p := (ih.append guard).after (m:=20) 12 (by decide)
    rw [Nat.mul_succ,run_add,Int.natCast_add,state]
    intro i hi
    rw [beat,Nat.testBit_and,show (Plan.Packed.ones 20).testBit i = true by simp [hi],Bool.and_true]
    exact p i hi

private theorem returns : ∀ j ≥ 0, frame seed (12*32) j = seed j := by
  intro j hj
  by_cases lt : j < 20
  · have eq := follow 32 j.toNat (by omega)
    rw [show state 32 = initial by decide +kernel,first _ (by omega),
      show (0:Int)+↑j.toNat = j by omega,
      show ↑(12*32:Nat)+↑j.toNat = j+↑(12*32:Nat) by omega] at eq
    exact eq.symm
  exact (outside 32 j (by omega)).trans (patch.2 j (by omega)).symm

private theorem start : Ready seed 0 (pulse true) [] := by
  constructor
  · intro k i hi
    rw [patch.2 _ (by omega)]
    rw [show (0:Int)-20*(↑k+1)=20*(-↑k-1) by omega]
    exact tile_at _ i hi
  · exact first.replace (by decide) (by decide +kernel)

/-- This same seed supplies infinitely many taps. -/
def ruler : Engine where
  x := seed
  period := 32
  delay := 0
  flag := true
  fast := by decide
  reset := returns
  left := start.tape
  launch := start

theorem spacing (i : Nat) : ruler.spacing i = 384*2^i := by
  change 12*(32*2^i) = _
  omega

theorem horizon (i : Nat) :
    i ≤ ruler.tap i ∧ ruler.tap i ≤ 640*2^i-15 :=
  ⟨ruler.distance i,by
    have z := ruler.bounded i
    change ruler.tap i ≤ 20*(32*2^i-0)-15 at z
    omega⟩

def phase (k : Nat) := frame seed (384*k)

theorem finite (k : Nat) (j : Int) (h : j < 14-768*↑k ∨ 14 < j) :
    phase k j = background j := by
  rw [phase,show 384*k = 12*(32*k) by omega]
  exact outside (32*k) _ (by omega)

/-- An odd multiple of 2^i has its nearest mismatch at tap i.
This gives the exact unary search distance at each positive launch. -/
theorem nearest (i m : Nat) :
    Rightmost (phase (2^i*(2*m+1))) seed (site (ruler.tap i)) := by
  have eq : phase (2^i*(2*m+1)) =
      frame ruler.x (ruler.spacing i*(2*m+1)+0) := by
    rw [phase,spacing,Nat.add_zero,Nat.mul_assoc]
    rfl
  rw [eq]
  constructor
  · rw [ruler.parity,show decide ((2*m+1)%2 = 1) = true by simp,origin]
    exact (show ∀ b : Bool, (b ^^ true) ≠ b by decide) _
  · have h := ruler.intact i (2*m+1) 0
    rw [origin] at h
    exact h

theorem decompose (k : Nat) (pos : 0 < k) :
    ∃ i m, k = 2^i*(2*m+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases even : k%2 = 0
    · obtain ⟨i,m,h⟩ := ih (k/2) (by omega) (by omega)
      exact ⟨i+1,m,by rw [Nat.pow_succ,Nat.mul_right_comm,← h]; omega⟩
    exact ⟨0,k/2,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩

theorem all_launches (k : Nat) (pos : 0 < k) :
    ∃ i, Rightmost (phase k) seed (site (ruler.tap i)) ∧
      ∀ j, Rightmost (phase k) seed (site (ruler.tap j)) → j = i := by
  obtain ⟨i,m,rfl⟩ := decompose k pos
  refine ⟨i,nearest i m,?_⟩
  intro j h
  have eq := h.unique (nearest i m)
  have strict (a b : Nat) (lt : a < b) : ruler.tap a < ruler.tap b := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases r : a = b
      · rw [r]; exact ruler.grows b
      exact Nat.lt_trans (ih (by omega)) (ruler.grows b)
  unfold site at eq
  by_cases lt : i < j
  · have := strict _ _ lt
    omega
  by_cases gt : j < i
  · have := strict _ _ gt
    omega
  omega

/-- At these read times the actual digit is the complemented bit of
the launch number. The neighboring update consumes it immediately. -/
theorem counter (i m : Nat) :
    let t := ruler.tick i m
    let j := ruler.location i m
    let b := decide (m%2 = 0)
    run seed t j = b ∧ run seed t (j+1) = false ∧
    run seed (t+1) j = (run seed t (j-1) ^^ b) :=
  ruler.fires rfl i m

end Rule30.Ruler

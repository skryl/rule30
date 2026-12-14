import Rule30.RetainBranch

/-!
A compact example with two blank tails. One 24-cell control word, five
arbitrary cells, 512 ticks per round. This separate finite circuit
has the same write, retention, opposite branch and low-to-high XOR as
the unbounded family. Here the two selected data cells are read at
different visits and a second bank shares one of them.
-/
namespace Rule30.Rotor.Retain.Demo
open Ruler Plan.Packed

def program := 0xb299a0

def Ready (x : Row) : Prop := ∀ k : Nat, x (1+k)=program.testBit k

structure Live where
  data : Triple
  target : Bool
  extra : Bool
  deriving DecidableEq, Repr

def peek (x : Row) := Live.mk (reg x 0) (x (-3)) (x (-4))

def Live.index (s : Live) := 4*s.data.index+2*s.target.toNat+s.extra.toNat

def seed (s : Live) : Row := fun i =>
  if i< -4 then false else if i≤0 then s.index.testBit (i+4).toNat
  else program.testBit (i-1).toNat

theorem ready (z : Live) : Ready (seed z) := by
  intro k
  rw [seed,if_neg (by omega),if_neg (by omega),show (1+(k:Int)-1).toNat=k by omega]

theorem loaded (z : Live) : peek (seed z)=z := by
  rcases z with ⟨⟨a,b,c⟩,d,e⟩;decide +revert +kernel

theorem blank (z : Live) (i : Int) (out : i< -4 ∨ 24<i) : seed z i=false := by
  unfold seed
  rcases out with lo|hi
  · exact if_pos lo
  rw [if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show program<2^24 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Triple.update (z : Retain.Triple) : Retain.Triple :=
  ⟨!z.addr,z.low ^^ z.addr,z.high ^^ z.low⟩

def Trace (r : Nat → Live) : Prop :=
  let z := r 0
  let a := r 94
  let b := r 108
  let c := r 240
  let d := r 304
  let w := r 338
  let q := r 512
  a.data=z.data.read ∧ a.target=(z.target ^^ z.data.selected) ∧
  b.data.low=a.data.low ∧
  c.data.high=(b.data.high ^^ !b.data.low) ∧ c.target=(b.target ^^ b.data.low) ∧
  c.extra=(b.extra ^^ (if b.data.low then b.target else b.data.high)) ∧
  d.data.addr=(!z.data.addr) ∧ d.data.low=z.data.low ∧
  d.data.high=(z.data.high ^^ a.data.low) ∧
  w.data=d.data.write ∧ q.data=w.data ∧ q.data=Triple.update z.data

instance (r : Nat → Live) : Decidable (Trace r) := by unfold Trace;infer_instance

private def initial := 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000ffffffff0000000000000000000000000000000000000000ffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa

private def execute (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => execute (update 32 r) n

private def obs (r j : Nat) :=
  Live.mk ⟨bit 32 r 4 j,bit 32 r 3 j,bit 32 r 2 j⟩ (bit 32 r 1 j) (bit 32 r 0 j)

private theorem start_ok (z : Live) :
    z.index<32 ∧ obs initial z.index=z := by
  rcases z with ⟨⟨a,b,c⟩,d,e⟩;decide +revert +kernel

set_option exponentiation.threshold 1024 in
private theorem hi (k j : Nat) (lt : j<32) :
    bit 32 initial (5+k) j=program.testBit k := by
  by_cases e : k<24
  · exact (show ∀ k : Fin 24, ∀ j : Fin 32,
      bit 32 initial (5+k.val) j.val=program.testBit k.val by decide +kernel)
      ⟨_,e⟩ ⟨_,lt⟩
  rw [bit,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show initial<2^928 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show program<2^24 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem checked :
    (execute initial 512) >>> 160 = initial >>> 160 ∧
    ∀ j : Fin 32, Trace (fun t => obs (execute initial t) j.val) := by decide +kernel

private def Tracks (x : Row) (r k : Nat) :=
  ∀ i : Nat, x (-4+i) = bit 32 r i k

variable {x : Row} {r k : Nat}

private theorem init (h : Ready x) : Tracks x initial (peek x).index := by
  obtain ⟨lt,z⟩ := start_ok (peek x)
  intro i
  by_cases t : i<5
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact (congrArg Live.extra z).symm
    · exact (congrArg Live.target z).symm
    · exact (congrArg (fun u => u.data.high) z).symm
    · exact (congrArg (fun u => u.data.low) z).symm
    · exact (congrArg (fun u => u.data.addr) z).symm
  rw [show -4+(i:Int)=1+↑(i-5:Nat) by omega,h,← hi _ _ lt,show 5+(i-5)=i by omega]

private theorem Tracks.later (h : Tracks x r k) (t : Nat) : Tracks (frame x t) (execute r t) k := by
  induction t generalizing r x with
  | zero => rw [origin,execute];exact h
  | succ t ih =>
    rw [execute,show t+1=1+t by omega,add]
    apply ih
    intro i
    rw [tick,show -4+(i:Int)+1= -4+↑(i+1:Nat) by omega,show -4+(i:Int)+2= -4+↑(i+2:Nat) by omega,
      h,h,h,update_bit];rfl

theorem Ready.repeat (h : Ready x) : Ready (frame x 512) := by
  intro k
  rw [show 1+(k:Int)= -4+↑(5+k:Nat) by omega,(init h).later 512,
    ← hi k _ (start_ok (peek x)).1,bit,bit,
    show 32*(5+k)+(peek x).index=160+(32*k+(peek x).index) by omega,
    ← Nat.testBit_shiftRight,checked.1,Nat.testBit_shiftRight]

theorem Ready.trace (h : Ready x) : Trace (fun t => peek (frame x t)) := by
  have e : (fun t => peek (frame x t))=
      fun t => obs (execute initial t) (peek x).index := by
    funext t
    have a := (init h).later t
    exact congrArg (fun row : Nat → Bool =>
      Live.mk ⟨row 4,row 3,row 2⟩ (row 1) (row 0)) (funext a)
  rw [e]
  exact checked.2 ⟨_,(start_ok (peek x)).1⟩

theorem Ready.later (h : Ready x) (m : Nat) : Ready (frame x (512*m)) := by
  induction m with
  | zero => rw [Nat.mul_zero,origin];exact h
  | succ m ih => rw [Nat.mul_succ,add];exact ih.repeat

theorem forever (z : Live) (m : Nat) :
    Trace (fun t => peek (frame (seed z) (512*m+t))) := by
  simp only [add]
  exact ((ready z).later m).trace

/-- At tick 338 any replacement of the three live wires lasts the
next 174 ticks. Every subsequent round still has the same control
word and the two diagnostic branches follow the same laws. -/
theorem Ready.gap (h : Ready x) {y : Row} (same : Above y (frame x 338) 0) :
    reg (frame y 174) 0=reg y 0 ∧ Ready (frame y 174) := by
  obtain ⟨z,a,b⟩ := realize x y 0 338
  have v : Ready z := fun k => (a _ (by omega)).trans (h _)
  have c := (a.after 338).thenEq same.symm
  have e := c.simple b 174
  rw [← add,show 338+174=512 by rfl] at e
  have f : reg (frame z 512) 0=reg (frame z 338) 0 :=
    v.trace.2.2.2.2.2.2.2.2.2.2.1
  have r := same.after 174
  rw [← add,show 338+174=512 by rfl] at r
  exact ⟨e.symm.trans (f.trans b),fun k => (r _ (by omega)).trans (h.repeat _)⟩

private theorem Ready.controls (h : Ready x) :
    frame x 108 (-1)=(x (-1) ^^ !x 0) ∧
    frame x 338 (-2)=(x (-2) ^^ x (-1)) ∧ frame x 512 (-2)=frame x 338 (-2) := by
  have a := h.trace
  dsimp only [Trace,origin] at a
  obtain ⟨e,_,v,_,_,_,_,_,_,_,w,q⟩ := a
  have b := congrArg Retain.Triple.low e
  have c := congrArg Retain.Triple.high q
  have d := congrArg Retain.Triple.high w
  simp only [peek,reg,Retain.Triple.read,Triple.update] at b c d v
  exact ⟨v.trans b,d.symm.trans c,d⟩

private theorem compare {a b w : Row}
    (u : reg a 0=reg w 0) (r : Ready a)
    (v : reg b 0=reg (invert w (-1)) 0) (s : Ready b) :
    frame a 108 (-1)≠frame b 108 (-1) ∧
    frame a 338 (-2)≠frame b 338 (-2) ∧
    frame a 512 (-2)≠frame b 512 (-2) := by
  let y := invert w (-1)
  have ea : a 0=b 0 := (congrArg Retain.Triple.addr u).trans
    ((show w 0=y 0 by simp [y,invert]).trans (congrArg Retain.Triple.addr v).symm)
  have eh : a (-2)=b (-2) := (congrArg Retain.Triple.high u).trans
    ((show w (-2)=y (-2) by simp [y,invert]).trans (congrArg Retain.Triple.high v).symm)
  have el : b (-1)=(!a (-1)) := by
    have q : a (-1)=w (-1) := congrArg Retain.Triple.low u
    have t : b (-1)=y (-1) := congrArg Retain.Triple.low v
    rw [q,t];exact if_pos rfl
  obtain ⟨c,d,f⟩ := r.controls
  obtain ⟨g,j,k⟩ := s.controls
  rw [f,k,c,d,g,j]
  change (a (-1) ^^ !a 0)≠(b (-1) ^^ !b 0) ∧
    (a (-2) ^^ a (-1))≠(b (-2) ^^ b (-1)) ∧
    (a (-2) ^^ a (-1))≠(b (-2) ^^ b (-1))
  rw [ea,eh,el];simp

/-- After any number of rounds, invert only the low cell at tick 338.
The next choice, the high write and the following high input all change. -/
theorem Ready.test (h : Ready x) :
    let w := frame x 338
    let y := invert w (-1)
    let a := frame w 174
    let b := frame y 174
    frame a 108 (-1)≠frame b 108 (-1) ∧
    frame a 338 (-2)≠frame b 338 (-2) ∧
    frame a 512 (-2)≠frame b 512 (-2) := by
  let w := frame x 338
  let y := invert w (-1)
  let a := frame w 174
  let b := frame y 174
  obtain ⟨u,r⟩ := h.gap (y:=w) (fun _ _ => rfl)
  obtain ⟨v,s⟩ := h.gap (y:=y) (fun _ hi => if_neg (by omega))
  exact compare u r v s

end Rule30.Rotor.Retain.Demo

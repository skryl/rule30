import Rule30.CoupledCPU

namespace Rule30.CoupledCPU
open Plan.Packed
abbrev Op := Fin 4096
abbrev Register := Bool × Bool
abbrev State := Register × Register

def value (s : Register) := s.1.toNat + 2*s.2.toNat
def dec (s : Register) : Register := (!s.1, s.2 ^^ (!s.1))
def apply (op : Op) (x y : Register) : Register :=
  (y.1 ^^ op.val.testBit (value x),
   y.2 ^^ op.val.testBit (4+value x+4*y.1.toNat))
def tick (op : Op) (s : State) : State := (dec s.1,apply op s.1 s.2)
def iterate (op : Op) (s : State) : Nat → State
  | 0 => s
  | n+1 => tick op (iterate op s n)

def layout (f : Op) (s : State) (i : Nat) : Bool :=
  if i < 42 then match i with
  | 0 => s.2.2
  | 1 => program 1 f
  | 2 => s.2.1
  | 3 => program 0 f
  | 4 => s.1.2
  | 5 => s.1.1
  | j+6 => program (j+2) f
  else false

def Placed (x : Row) (o : Int) (f : Op) (s : State) :=
  ∀ i : Nat, x (o+i) = layout f s i

def seed (f : Op) (s : State) : Row := fun i =>
  if i < 0 then false else layout f s i.toNat

theorem prepared (f : Op) (s : State) : Placed (seed f s) 0 f s := by
  intro i
  simp [seed]

theorem finite (f : Op) (s : State) (i : Int) (h : i < 0 ∨ 42 ≤ i) :
    seed f s i = false := by
  unfold seed
  split
  · rfl
  rw [layout.eq_def,if_neg (by omega)]

private theorem blocks_bit (w : Nat) (f : Nat → Nat) {k j n : Nat}
    (hk : k < n) (hj : j < w) :
    bit w (blocks w f n) k j = (f k).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    by_cases lt : k < n
    · rw [join_left hj lt, ih lt]
    rw [show k = n by omega, join_right (Nat.le_refl _)]
    simp [bit]

def lane (s : State) := value s.1 + 4*value s.2
def index (f : Op) (s : State) := 16*(f.val%32) + lane s

private theorem small : ∀ s : State, lane s < 16 := by rintro ⟨⟨a,b⟩,c,d⟩;decide +revert +kernel
private theorem strip_bit (f : Op) (s : State) (i n : Nat) (b : Nat → Nat → Nat) :
    bit 512 (strip (f.val/32) b n) i (index f s) =
    if i < n then (b i f.val).testBit (lane s) else false := by
  have l := small s
  have a : index f s < 512 := by unfold index;omega
  rw [strip]
  split
  · rename_i h
    rw [join_left a h, blocks_bit _ _ h a]
    change bit 16 (blocks 16 (fun k => b i (32*(f.val/32)+k)) 32)
      (f.val%32) (lane s) = _
    rw [blocks_bit _ _ (Nat.mod_lt _ (by decide)) l,
      show 32*(f.val/32)+f.val%32=f.val by omega]
  rw [join_right (by omega)]
  simp [bit]

private theorem repeated (s : State) (u : Bool) :
    (if u then (0xffff:Nat) else 0).testBit (lane s) = u := by
  rcases s with ⟨⟨a,b⟩,c,d⟩;decide +revert +kernel

private theorem inputs : ∀ s : State,
    Nat.testBit 0xff00 (lane s) = s.2.2 ∧
    Nat.testBit 0xf0f0 (lane s) = s.2.1 ∧
    Nat.testBit 0xcccc (lane s) = s.1.2 ∧
    Nat.testBit 0xaaaa (lane s) = s.1.1 ∧
    Nat.testBit 0x5555 (lane s) = (!s.1.1) ∧
    lane s%4 = value s.1 ∧ 4+lane s%8 = 4+value s.1+4*s.2.1.toNat := by rintro ⟨⟨a,b⟩,c,d⟩;decide +revert +kernel

private theorem input_bit (f : Op) (s : State) (i : Nat) :
    bit 512 (initial (f.val/32)) i (index f s) = layout f s i := by
  rw [initial,strip_bit,layout.eq_def]
  split
  · obtain ⟨a,b,c,d,_⟩ := inputs s
    match i with
    | 0 => exact a
    | 1 => exact repeated s _
    | 2 => exact b
    | 3 => exact repeated s _
    | 4 => exact c
    | 5 => exact d
    | _+6 => exact repeated s _
  rfl

private theorem output_bit (f : Op) (s : State) (i : Nat) :
    bit 512 (result (f.val/32)) i (index f s) = layout f (tick f s) i := by
  have r (u v : Nat) : bit 512 (u ^^^ v) i (index f s) =
      (bit 512 u i (index f s) ^^ bit 512 v i (index f s)) := Nat.testBit_xor ..
  rw [result,r,input_bit,strip_bit]
  have a := small s
  obtain ⟨_,_,_,_,j,k,l⟩ := inputs s
  match i with
  | 0 => simp [mask,pack_bit,a,layout,l,tick,apply]
  | 1 => simp [mask,layout,tick]
  | 2 => simp [mask,pack_bit,a,layout,k,tick,apply]
  | 3 => simp [mask,layout,tick]
  | 4 => simp [mask,layout,j,tick,dec]
  | 5 =>
    have full : Nat.testBit 0xffff (lane s) = true := repeated s true
    simp [mask,layout,full,tick,dec]
  | z+6 => simp [layout,show ¬ z+6<6 by omega]

private theorem simulate {r j : Nat} {x : Row} {o : Int}
    (h : ∀ i : Nat, bit 512 r i j = x (o+i)) (t i : Nat) :
    bit 512 (evolve r t) i j = run x t (o+t+i) := by
  induction t generalizing x o r with
  | zero => simpa [evolve,run] using h i
  | succ t ih =>
    rw [evolve,show t+1=1+t by omega,run_add,show o+↑(1+t)+i=o+1+↑t+i by omega]
    apply ih
    intro k
    rw [update_bit,h,h,h,run]
    simp only [step,run]
    congr 1 <;> congr 1 <;> omega

variable {x : Row} {o : Int} {f : Op} {s : State}
theorem Placed.once (h : Placed x o f s) :
    Placed (run x 1024) (o+1024) f (tick f s) := by
  intro i
  have a (j : Nat) := (input_bit f s j).trans (h j).symm
  rw [show (1024:Int)=↑(1024:Nat) by rfl,← simulate a 1024 i,
    verified ⟨f.val/32,by omega⟩,output_bit]

theorem Placed.forever (h : Placed x o f s) (n : Nat) :
    Placed (run x (1024*n)) (o+↑(1024*n)) f (iterate f s n) := by
  induction n with
  | zero => simpa [run,iterate] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih.once


def parse (i : Nat) : Register := (i.testBit 0,i.testBit 1)
def opBits (g : Register → Bool) (h : Register → Bool → Bool) (i : Nat) :=
  if i < 4 then g (parse i) else h (parse (i-4)) ((i-4).testBit 2)

def compile (g : Register → Bool) (h : Register → Bool → Bool) : Op :=
  ⟨pack (opBits g h) 12,pack_lt ..⟩

theorem compiled (g : Register → Bool) (h : Register → Bool → Bool) (x y : Register) :
    tick (compile g h) (x,y) = (dec x, (y.1 ^^ g x, y.2 ^^ h x y.1)) := by
  have eq (s : Register) (b : Bool) :
      value s < 4 ∧ parse (value s)=s ∧
      4+value s+4*b.toNat < 12 ∧ 4 ≤ 4+value s+4*b.toNat ∧
      parse (4+value s+4*b.toNat-4)=s ∧
      (4+value s+4*b.toNat-4).testBit 2=b := by
    rcases s with ⟨a,c⟩; decide +revert +kernel
  obtain ⟨lo,hit,hi,ge,out,carry⟩ := eq x y.1
  simp only [tick,apply,compile,pack_bit,show value x<12 by omega,lo,hi,decide_true,
    Bool.true_and,opBits,if_pos lo,if_neg (Nat.not_lt_of_ge ge),hit,out,carry,if_true]

def down : Op := 0x011
def up : Op := 0x101
def swing : Op := 0x415

theorem decrement (x : Register) : value (dec x) = (value x+3)%4 := by
  rcases x with ⟨a,b⟩;decide +revert +kernel

theorem conditional (x y : Register) :
    value (apply down x y) = (if value x=0 then (value y+3)%4 else value y) ∧
    value (apply up x y) = (if value x=0 then (value y+1)%4 else value y) ∧
    value (apply swing x y) =
      (if value x=0 then (value y+3)%4 else if value x=2 then (value y+1)%4 else value y) := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩;decide +revert +kernel

def zero : Register := (false,false)
def changed (s : State) : State := (s.1,(!s.2.1,s.2.2))

theorem Placed.flip (h : Placed x o f s) :
    Placed (fun i => if i=o+2 then !x i else x i) o f (changed s) := by
  intro i
  dsimp only
  rw [h i]
  match i with
  | 0 => simp [layout,changed,show o ≠ o+2 by omega]
  | 1 => simp [layout,changed,show o+1 ≠ o+2 by omega]
  | 2 => simp [layout,changed]
  | 3 => simp [layout,changed,show o+3 ≠ o+2 by omega]
  | 4 => simp [layout,changed,show o+4 ≠ o+2 by omega]
  | 5 => simp [layout,changed,show o+5 ≠ o+2 by omega]
  | a+6 => simp [layout,changed,show o+(↑a+6) ≠ o+2 by omega]

theorem repeat_swing (s : State) (k : Nat) : iterate swing s (4*k)=s := by
  have p (z : State) : tick swing (tick swing (tick swing (tick swing z))) = z := by
    rcases z with ⟨⟨a,b⟩,c,d⟩;decide +revert +kernel
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,iterate,iterate,iterate,iterate,p,ih]

/-- Start the diagnostic at the output of a decrement selected by X=0.
Hold the two independent copies for one round. At the next update X=2,
the edited low bit changes the high-bit carry. The same comparison
survives every subsequent group of four rounds. -/
theorem downstream (s : Register) (k : Nat)
    (a : Placed x o swing (tick swing (zero,s))) :
    let y : Row := fun i => if i=o+2 then !x i else x i
    let t := 1024*(4*k+1)
    let j := o+↑t
    run x t j = run y t j ∧
    run x (t+1024) (j+1024) ≠ run y (t+1024) (j+1024) := by
  let y : Row := fun i => if i=o+2 then !x i else x i
  let t := 1024*(4*k+1)
  let j := o+↑t
  have ux := a.forever (4*k+1)
  have uy := a.flip.forever (4*k+1)
  rw [iterate,repeat_swing] at ux uy
  have p := ux 0
  have q := uy 0
  have u := ux.once 0
  have v := uy.once 0
  simp only [Int.natCast_zero,Int.add_zero,← run_add] at p q u v
  dsimp only
  rw [p,q,u,v]
  change ((tick swing (tick swing (zero,s))).2.2 =
    (tick swing (changed (tick swing (zero,s)))).2.2 ∧
    (tick swing (tick swing (tick swing (zero,s)))).2.2 ≠
    (tick swing (tick swing (changed (tick swing (zero,s))))).2.2)
  rcases s with ⟨b,c⟩;cases b <;> cases c <;> decide +kernel

end Rule30.CoupledCPU

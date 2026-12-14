import Rule30.NandPersistence

/-!
A finite section with arbitrary data and two independently
supplied masks. Three packets per storage cell allow independent
selection in each of the first two passes. No state of the
ongoing computation is needed to construct the row.
-/
namespace Rule30.NandPair.Sweep
open Pulse BlockReturn

structure Slot where
  data : Bool
  first : Bool
  second : Bool

/-- A mask packet, the two-data packet and an unconditional
reset packet. After the finite prefix use the standard tail. -/
def encode (m : Nat) (f : Nat → Slot) : Program := fun k =>
  if k < 3*m then
    let c := f (k/3)
    if k%3=0 then (c.first,false)
    else if k%3=1 then (c.data,!c.second)
    else (false,false)
  else (true,false)

def row (m : Nat) (f : Nat → Slot) := seed (encode m f) true

theorem finite_patch (m : Nat) (f : Nat → Slot) :
    (∀ i < -1398*(m:Int), row m f i =
      (packet (true,false)).testBit (465-(-i-1).toNat%466)) ∧
    ∀ i ≥ 4, row m f i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ho : encode m f ((-i-1).toNat/466) = (true,false) := by
      rw [encode,if_neg (by omega)]
    simp only [row,seed,Packet.Machine.initial,hn,if_true,show reader.width=466 by rfl,ho]
    rfl
  intro i hi
  exact blank (encode m f) true i (by omega)

variable {m n i : Nat} (f : Nat → Slot)

def stage (i : Nat) := 3*i+1

theorem stored (hi : i < m) :
    encode m f (stage i) = ((f i).data,!(f i).second) ∧
    eval (encode m f) true (stage i) = !(f i).first := by
  have start : eval (encode m f) true (3*i) = true := by
    cases i with
    | zero => rfl
    | succ k =>
      have e : encode m f (3*k+2) = (false,false) := by
        simp only [encode,if_pos (show 3*k+2<3*m by omega),
          if_neg (show ¬(3*k+2)%3=0 by omega),if_neg (show ¬(3*k+2)%3=1 by omega)]
      rw [show 3*(k+1)=3*k+2+1 by omega,eval,e]
      simp [nand]
  have op : encode m f (3*i) = ((f i).first,false) := by
    simp only [encode,if_pos (show 3*i<3*m by omega),
      if_pos (show 3*i%3=0 by omega),show 3*i/3=i by omega]
  unfold stage
  constructor
  · simp only [encode,if_pos (show 3*i+1<3*m by omega),if_neg (show ¬(3*i+1)%3=0 by omega),
      if_pos (show (3*i+1)%3=1 by omega),show (3*i+1)/3=i by omega]
  rw [eval,start,op]
  simp [nand]

/-- Both independently programmed controls are physical sites.
Each toggles the same storage ray on its own sweep. The third
sweep restores the original data by XOR of the two controls. -/
structure Visit (r : Row) (n i : Nat) (c : Slot) : Prop where
  preload : cell r (whenAt n 0 i+155) (left i) = c.data
  source : cell r (whenAt n 0 i+37) (left i+196) = !c.first
  written : cell r (whenAt n 0 i+160) (left i) = (c.data ^^ c.first)
  donor : cell r (whenAt n 1 i+174) (left i+3) = c.second
  again : cell r (whenAt n 1 i+179) (left i) = (c.data ^^ c.first ^^ c.second)
  copy : cell r (whenAt n 2 i+179) (left i+1) = (c.first ^^ c.second)
  restore : cell r (whenAt n 2 i+180) (left i) = c.data
  second : Feed r (left i) (whenAt n 0 i+160) (whenAt n 1 i+160)
    (whenAt n 1 i+179) c.second
  third : Feed r (left i) (whenAt n 1 i+179) (whenAt n 2 i+179)
    (whenAt n 2 i+180) (c.first ^^ c.second)
  next : Feed r (left i) (whenAt n 2 i+180) (whenAt (n+1) 0 i+155)
    (whenAt (n+1) 0 i+160) c.first

theorem source (p : Program) (s : Bool) (hi : i ≤ n) :
    cell (seed p s) (whenAt n 0 i+37) (left i+196) = eval p s i := by
  rw [suffix p s hi 0 37 _ (by omega),cell,
    show left i+196+↑(clock i+37:Nat)=index i-18 by unfold left clock index;omega]
  exact (program p s i).2.1

theorem capacity (hi : i < m) (enough : stage i ≤ n) :
    Visit (row m f) n (stage i) (f i) := by
  let p := encode m f
  have e := stored f hi
  have first := visit p true enough 0
  have second := visit p true enough 1
  have third := visit p true enough 2
  have c := source p true enough
  have g := reuse p true enough
  have a := first.pair.old1
  have b := first.writes.1
  have d := second.controls.2
  have u := second.later
  have v := third.copy
  have w := third.restored
  dsimp only at g
  rw [second.controls.2,first.writes.2] at g
  have eq : ∀ x y : Bool, ((!y) ^^ !x) = (x ^^ y) := by decide
  simp only [p,e.1,e.2,two,one,Bool.not_not,eq] at a b c d u v w g
  exact ⟨a,c,b,d,u,v,w,g.1,g.2.1,g.2.2⟩

/-- Two consecutive storage addresses form a bank. The first
and second choices of destination are independent. -/
structure Bank where
  low : Bool
  high : Bool
  a : Bool
  b : Bool

def unpack (f : Nat → Bank) (i : Nat) : Slot :=
  let q := f (i/2)
  if i%2=0 then ⟨q.low,!q.a,!q.b⟩ else ⟨q.high,q.a,q.b⟩

theorem banks (g : Nat → Bank) (hi : i < m) (enough : 6*m ≤ n) :
    let r := row (2*m) (unpack g)
    let b := g i
    Visit r n (stage (2*i)) ⟨b.low,!b.a,!b.b⟩ ∧
    Visit r n (stage (2*i+1)) ⟨b.high,b.a,b.b⟩ := by
  have a := capacity (unpack g) (by omega : 2*i < 2*m)
    (by unfold stage;omega : stage (2*i) ≤ n)
  have b := capacity (unpack g) (by omega : 2*i+1 < 2*m)
    (by unfold stage;omega : stage (2*i+1) ≤ n)
  have e : unpack g (2*i) = ⟨(g i).low,!(g i).a,!(g i).b⟩ := by
    simp only [unpack,show 2*i/2=i by omega,if_pos (show 2*i%2=0 by omega)]
  have h : unpack g (2*i+1) = ⟨(g i).high,(g i).a,(g i).b⟩ := by
    simp only [unpack,show (2*i+1)/2=i by omega,if_neg (show ¬(2*i+1)%2=0 by omega)]
  rw [e] at a
  rw [h] at b
  exact ⟨a,b⟩

end Rule30.NandPair.Sweep

import Rule30.BobbinLogicTailPrimeEpochSwitchStripStock

/-! A periodic block produces an unbounded countdown on the growing
orbits. Four ticks suffice for every block count. The last input
pin in the fixed trailer selects the eventual exit delay. -/
namespace Rule30.WriteChain.Strip.Launch

def copies (f : Word → Word) : Nat → Word → Word
  | 0,w => w
  | n+1,w => f (copies f n w)

private theorem head {f : Word → Word} {a : Bool} {w : Word}
    (p : ∀y,atBit (f y) 0=a) (q : atBit w 0=a) (n : Nat) :
    atBit (copies f n w) 0=a := by
  cases n with
  | zero => exact q
  | succ n => exact p _

private theorem repeatRaw (f g : Word → Word) (u a : Bool)
    (p : ∀y,atBit (f y) 0=a)
    (q : ∀y,atBit y 0=a → raw u (f y)=g (raw u y))
    {w : Word} (h : atBit w 0=a) (n : Nat) :
    raw u (copies f n w)=copies g n (raw u w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,q _ (head p h n),ih,copies]

def block0 (w : Word) : Word := false::false::true::false::true::false::w
def block1 (w : Word) : Word := false::true::true::false::true::true::w
def block2 (w : Word) : Word := false::true::false::false::true::false::w
def block3 (w : Word) : Word := true::true::true::true::true::true::w
def block4 (w : Word) : Word := false::false::false::false::false::false::w

def west0 (w : Word) : Word := true::false::false::false::true::true::true::false::true::false::w
def west1 (w : Word) : Word := true::false::false::false::true::true::w
def west2 (w : Word) : Word := true::false::w

def east0 (b : Bool) (v : Word) : Word :=
  false::false::true::false::true::false::true::true::true::false::false::b::false::false::(v++[true])
def east1 (b : Bool) (v : Word) := raw false (east0 b v)
def east2 (b : Bool) (v : Word) := raw true (east1 b v)
def east3 (b : Bool) (v : Word) := raw false (east2 b v)
def east4 (b : Bool) (v : Word) := raw true (east3 b v)

def input (m : Nat) (b : Bool) (v : Word) :=
  west0 (copies block0 (2*m) (east0 b v))

def receiver (b : Bool) (v : Word) := (east4 b v).drop 10

private theorem setup (b : Bool) (v : Word) :
    atBit (east0 b v) 0=false ∧ atBit (east1 b v) 0=false ∧
    atBit (east2 b v) 0=false ∧ atBit (east3 b v) 0=true ∧
    east4 b v=stock 1 b (receiver b v) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem phase0 (n : Nat) {w : Word} (h : atBit w 0=false) :
    raw false (copies block0 n w)=copies block1 n (raw false w) := by
  refine repeatRaw block0 block1 false false (fun _ => rfl) ?_ h n
  intro y l
  simp only [block0,block1,raw,atBit,l]
  rfl

private theorem phase1 (n : Nat) {w : Word} (h : atBit w 0=false) :
    raw true (copies block1 n w)=copies block2 n (raw true w) := by
  refine repeatRaw block1 block2 true false (fun _ => rfl) ?_ h n
  intro y l
  simp only [block1,block2,raw,atBit,l]
  rfl

private theorem phase2 (n : Nat) {w : Word} (h : atBit w 0=false) :
    raw false (copies block2 n w)=copies block3 n (raw false w) := by
  refine repeatRaw block2 block3 false false (fun _ => rfl) ?_ h n
  intro y l
  simp only [block2,block3,raw,atBit,l]
  rfl

private theorem phase3 (n : Nat) {w : Word} (h : atBit w 0=true) :
    raw true (copies block3 n w)=copies block4 n (raw true w) := by
  refine repeatRaw block3 block4 true true (fun _ => rfl) ?_ h n
  intro y l
  simp only [block3,block4,raw,atBit,l]
  rfl

private theorem west0_step {w : Word} (h : atBit w 0=false) :
    tick (west0 w)=west1 (raw false w) := by
  simp only [tick,west0,west1,raw,atBit,h]
  rfl

private theorem west1_step (w : Word) :
    tick (west1 w)=west2 (raw true w) := by rfl

private theorem west2_step {w : Word} (h : atBit w 0=false) :
    tick (west2 w)=trim (raw false w) := by
  simp only [tick,west2,raw,atBit,h]
  rfl

private theorem strip {w : Word} (h : atBit w 0=true) : trim w=w := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have e : a=true := h
    rw [e]
    rfl

private theorem blank (n : Nat) (w : Word) : copies block4 n w=zeros (6*n) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,Nat.mul_succ];rfl

private theorem concat (n k : Nat) (w : Word) :
    zeros n (zeros k w)=zeros (k+n) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros,ih,←Nat.add_assoc,zeros]

theorem runFour (m : Nat) (b : Bool) (v : Word) :
    evolve (input m b v) 4=stock (3*m+1) b (receiver b v) := by
  obtain ⟨a,d,e,f,g⟩ := setup b v
  have l := head (f:=block0) (fun _ => rfl) a (2*m)
  have k := head (f:=block2) (fun _ => rfl) e (2*m)
  have c := head (f:=block3) (fun _ => rfl) f (2*m)
  change tick (tick (tick (tick (input m b v))))=_
  rw [input,west0_step l,phase0 _ a,←east1,west1_step,phase1 _ d,←east2,west2_step k,
    phase2 _ e,←east3,strip c,tick,phase3 _ f,←east4,blank]
  change trim (zeros (6*(2*m)) (east4 b v))=_
  rw [g,stock,concat,show 4*1+2+6*(2*m)=4*(3*m+1)+2 by omega]
  exact (active _ _ _).1

end Rule30.WriteChain.Strip.Launch

import Rule30.BobbinRelayRailPhysical

/-!
A finite certificate for S₅. Each of the 120 permutations fits in at
most eight instructions. The ordinary Rule 30 row uses the same code for
all five input states. The identity and one five-cycle have equal length
implementations using two opposite copies of the operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail
open RingScan
set_option Elab.async false

abbrev Word := List Bool

def eval : Word → State → State
  | [],a => a
  | b::w,a => eval w (act b a)

def decode : Nat → Nat → Word
  | 0,_ => []
  | k+1,n => if n≤1 then [] else n.testBit 0 :: decode k (n/2)

def lower (a b : State) : Nat := if a<b then 1 else 0

/-- Lexicographic rank of the permutation with first four images a,b,c,d. -/
def rank (a b c d : State) : Nat :=
  24*a.val+6*(b.val-lower a b)+2*(c.val-lower a c-lower b c)+
    (d.val-lower a d-lower b d-lower c d)

/-- Low bit first. A final high marks the end of each control word. -/
def table : List Nat := [
     1, 45, 54,  7, 31,246, 58, 80, 92,244,248,450,
   103, 35,  8, 78, 25,198, 10, 97,121, 52, 56, 66,
    15,118, 91, 63,  3, 22, 99, 33, 57, 20, 24,206,
   225, 26,120,194,249,116,122, 39,  9, 70, 93,160,
    88,252,161, 18,117,240, 41, 28, 67, 49,199, 16,
   123, 47, 11,104, 30,  2,224,125,102, 13, 55, 90,
    12,110, 71, 51,207, 17,124,233, 53,112,451,241,
    38,  5, 96, 61,247, 23, 98, 40, 59, 89,126, 14,
   105, 60,195,113, 21, 48, 46,  4, 79, 50,245, 19,
    27,232, 34,111,  6, 62, 32, 29, 81,253, 44,119]

def word (a b c d : State) := decode 8 (table[rank a b c d]?.getD 0)
def compile (f : State → State) := word (f 0) (f 1) (f 2) (f 3)
def OneToOne (f : State → State) := ∀ i j,f i=f j → i=j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem certificate (a b c d e : State) :
    a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e →
    let w := word a b c d
    w.length≤8 ∧ eval w 0=a ∧ eval w 1=b ∧ eval w 2=c ∧ eval w 3=d ∧ eval w 4=e := by
  decide +revert +kernel

theorem full (f : State → State) (h : OneToOne f) :
    (compile f).length≤8 ∧ ∀ i,eval (compile f) i=f i := by
  obtain ⟨l,a,b,c,d,e⟩ := certificate (f 0) (f 1) (f 2) (f 3) (f 4) (by
    repeat' first | apply And.intro | exact fun v => (by decide : _ ≠ _) (h _ _ v))
  refine ⟨l,fun i => ?_⟩
  have cases5 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert +kernel
  rcases cases5 with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

def installed (p : Program) (j : Nat) : Word → Prop
  | [] => True
  | b::w => p j=b ∧ installed p (j+1) w

theorem segment (p : Program) (a : State) (w : Word) (j : Nat) (h : installed p j w) :
    value a p (j+w.length)=eval w (value a p j) := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨e,h⟩ := h
    have u : value a p (j+1)=act b (value a p j) := by
      rw [value,update,Nat.zero_add,e];rfl
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega,
      ih _ h,u,eval]

theorem implements (f : State → State) (h : OneToOne f)
    (p : Program) (j : Nat) (ins : installed p j (compile f)) (a : State) :
    monitor (row (seed a p)) (j+(compile f).length) (time (j+(compile f).length))=
      bits (f (value a p j)) := by
  rw [raw,segment _ _ _ _ ins,(full f h).2]

def pair (b : Bool) : Word := decode 8 (if b then 454 else 460)

theorem contrast (a : State) (b : Bool) :
    (pair b).length=8 ∧ eval (pair b) a=(if b then (a+1) else a) := by
  decide +revert +kernel

theorem pairLayout (b : Bool) :
    pair b=[false,b,true,!b,false,false,true,true] := by decide +revert +kernel

def pad (w : Word) : Program := fun i => w[i]?.getD false

theorem installedPad (w : Word) : installed (pad w) 0 w := by
  have lemma' (u : Word) (j : Nat) (h : ∀ i,pad w (j+i)=pad u i) :
      installed (pad w) j u := by
    induction u generalizing j with
    | nil => trivial
    | cons b u ih =>
      refine ⟨h 0,ih (j+1) (fun i => ?_)⟩
      rw [Nat.add_assoc,Nat.add_comm 1 i,h]
      simp [pad]
  exact lemma' w 0 (fun i => by rw [Nat.zero_add])

theorem padTail (w : Word) (i : Nat) (l : w.length≤i) : pad w i=false := by
  rw [pad,List.getElem?_eq_none l];rfl

theorem orbit (f : State → State) (h : OneToOne f) :
    let w := compile f
    let p := pad w
    w.length≤8 ∧ (∃ b r, 0<r ∧ ∀ a, Repeats (seed a p) b r) ∧
      ∀ a, monitor (row (seed a p)) w.length (time w.length)=bits (f a) := by
  dsimp only
  refine ⟨(full f h).1,exterior (j:=(compile f).length) (k:=1) (by decide) ?_,fun a => ?_⟩
  · intro i
    rw [padTail _ _ (by omega),padTail _ _ (by omega)]
  simpa only [Nat.zero_add] using implements f h _ _ (installedPad _) a

end Rule30.ForwardLoom.Bobbin.Relay.Rail

import Rule30.FlareBobbinTwo

/-! Check each of the 155 initial FIFOs by direct execution until a proved outcome applies. The certificate is independent of the physical layout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open ForwardLoom.Bobbin.Fifo (pre send next put)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- A faster evaluator for the finite certificate. -/
def putAll (p : Digit) : Tape → Memory
  | [] => ⟨p,[]⟩
  | r::w => pre (put p r) (putAll (next p r) w)

theorem putAll_exact (p : Digit) (w : Tape) : putAll p w=send p w := by
  induction w generalizing p with
  | nil => rfl
  | cons r w ih => rw [putAll,send.cons,ih]

def jump (s : Memory) : Nat → Memory
  | 0 => s
  | n+1 => jump (putAll s.write s.ones) n

theorem jump_exact (s : Memory) (n : Nat) : jump s n=turns s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [jump,ih,putAll_exact,Nat.add_comm n 1,ForwardLoom.Bobbin.Fifo.turns.add]
    rfl

/-- Five bits per entry give a sweep at which to check the outcome. -/
def count (q : Digit) (j : Item) :=
  ([0x87210a40ac2110c0618000010200000520000,0x167218b50a82258c0618085110431306561063,
    0x1472168908c24188441088559c854186528ca3,0x6708ce308421084880a08218c2318c4210842,
    0x8000090210840008000000200000028000][q.val]! >>> (5*j.val))%32

def expects (q : Digit) (j : Item) :=
  ([0x6fad8418,0x50b4bba7,0x40aec025,0x52a148e9,0x40e00008][q.val]!).testBit j.val

def cert (q : Digit) (j : Item) :=
  let z := jump (init q j) (count q j)
  (z.ones.isEmpty==expects q j) && (z.ones.isEmpty ||
      (z.write==4 && z.ones.all (·!=3)) || decide (jump z 2=z))

private theorem verified : ∀ q : Digit,∀ j : Item,cert q j=true := by decide +kernel

theorem classified (q : Digit) (j : Item) : drains (init q j) ↔ expects q j=true := by
  have a := verified q j
  simp only [cert,jump_exact,Bool.and_eq_true,beq_iff_eq] at a
  let m := count q j
  have h : resolved (turns (init q j) m)=true := a.2
  rw [←a.1,List.isEmpty_iff,←answer h]
  constructor
  · rintro ⟨i,p⟩
    exact ⟨i,by rw [←ForwardLoom.Bobbin.Fifo.turns.add,Nat.add_comm];exact emptyTail p _⟩
  rintro ⟨i,p⟩
  exact ⟨m+i,by rw [ForwardLoom.Bobbin.Fifo.turns.add];exact p⟩

theorem ok (h : s.ones.length≤2) :
    drains s ↔ expects s.write (idOf s.ones)=true := by
  have g := classified s.write (idOf s.ones)
  rw [init,complete s.ones h] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

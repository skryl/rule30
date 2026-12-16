import Rule30.DoubleRelayBobbinTrackHeddle

/-! One physical register alternates between sites 1 and 2. Each
of the six two-input operations uses the current value of site 3.
Every input to this circuit is part of the same ordinary orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle
open Center.Reverse (word short crop)
set_option Elab.async false

def lane : Nat → Nat
  | 3 | 5 | 7 | 9 | 10 => 1
  | _ => 2

def combine (i : Nat) (a b : Bool) : Bool := match i with
  | 0 | 1 => !(a || b)
  | 2 | 4 | 6 => !a
  | 3 | 5 | 7 => !(a && b)
  | 10 => a ^^ b
  | _ => a

def register (x : Row) (t : Nat) := run x t (lane (t%11))

set_option maxHeartbeats 2000000 in
private theorem checked : ∀j : Fin 11,∀z : Fin 128,
    (mask j.val).testBit (z.val%64)=true →
    (change j.val z.val).testBit (lane ((j.val+1)%11))=
    combine j.val (z.val.testBit (lane j.val)) (z.val.testBit 3) := by
  decide +kernel

variable {x : Row} {i : Nat}

private theorem fit (i : Nat) : lane i<6 := by
  unfold lane;split <;> decide

theorem On.gate (h : On x i) (l : i<11) :
    Rule30.step x (lane ((i+1)%11))=combine i (x (lane i)) (x 3) := by
  have e : word x 0 7%64=word x 0 6 := crop ..
  have g := checked ⟨i,l⟩ ⟨word x 0 7,short ..⟩ (by rw [e];exact h.tape)
  dsimp only at g
  rw [←h.evolve,Center.word_bit _ _ (fit _),Center.word_bit _ _ (by have := fit i;omega),
      Center.word_bit _ _ (by decide)] at g
  simpa only [Int.zero_add] using g

theorem Ready.tick (h : Ready x) (t : Nat) :
    register x (t+1)=combine (t%11) (register x t) (run x t 3) := by
  rw [register,run,show (t+1)%11=(t%11+1)%11 by omega]
  exact (h.always t).gate (by omega)

/-- Six reads from one column, in chronological order. -/
def update (a : Bool) (u : Nat → Bool) :=
  ((((a || u 0) && !u 1) || !u 3 || !u 5 || !u 7) ^^ u 10)

def fresh (x : Row) (n d : Nat) := run x (11*n+d) 3

private theorem fold (a b c d e f g : Bool) :
    let z := combine 0 a b
    let z := combine 1 z c
    let z := combine 2 z false
    let z := combine 3 z d
    let z := combine 4 z false
    let z := combine 5 z e
    let z := combine 6 z false
    let z := combine 7 z f
    combine 10 z g=((((a || b) && !c) || !d || !e || !f) ^^ g) := by
  revert a b c d e f g
  decide +kernel

/-- The XOR is written into the very same physical cell used by
the next NOR. The eastern continuation is completely arbitrary. -/
theorem Ready.loop (h : Ready x) (n : Nat) :
    run x (11*(n+1)) 2=update (run x (11*n) 2) (fresh x n) := by
  have g (i : Nat) (l : i<11) :
      register x (11*n+(i+1))=
      combine i (register x (11*n+i)) (fresh x n i) := by
    rw [←Nat.add_assoc,h.tick,show (11*n+i)%11=i by omega]
    rfl
  have f (m : Nat) : run x (11*m) 2=register x (11*m) := by
    rw [register,show 11*m%11=0 by omega];rfl
  rw [f,f,show 11*(n+1)=11*n+(10+1) by omega]
  rw [g 10 (by decide),g 9 (by decide),g 8 (by decide),g 7 (by decide),
      g 6 (by decide),g 5 (by decide),g 4 (by decide),g 3 (by decide),
      g 2 (by decide),g 1 (by decide),g 0 (by decide)]
  exact fold _ _ _ _ _ _ _

theorem Ready.consume (h : Ready x) (n : Nat) :
    run x (11*(n+1)+1) 2=
      !(update (run x (11*n) 2) (fresh x n) || run x (11*(n+1)) 3) := by
  rw [←h.loop]
  have e := h.tick (11*(n+1))
  rw [register,register,show 11*(n+1)%11=0 by omega,
      show (11*(n+1)+1)%11=1 by omega] at e
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Heddle

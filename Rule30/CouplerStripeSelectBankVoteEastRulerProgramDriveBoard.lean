import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDrivePath

/-! A recurring two-address write. The accepted phase of the
address bit a is selected by one stored mode bit. The next
handoff uses the computed accumulator as its live guard. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

attribute [local irreducible] cell

theorem allValid (op a b c : Bool) (i : Fin 16) :
    valid 14 (code op a b c) i.val=true := by
  decide +revert +kernel

/-- Time for each successive transfer on the same orbit. -/
def dates (op : Bool) (r : Register) (t i : Nat) := time 14 (word op r) t i

structure Board (x : Row) (o : Int) (t : Nat) (op : Bool) (r : Register) : Prop where
  run : ∀i : Nat,i<16 →
    Move x (site o 14 i) (dates op r t i) (dates op r t (i+1))
  first : dates op r t 0=t
  before : dates op r t 16<t+32
  instruction : cell x t (o+6)=(!op)
  low : cell x (dates op r t 11) (o+3)=r.a
  high : cell x (dates op r t 12) (o+2)=r.b
  accumulator : cell x (dates op r t 14) o=r.c
  gate : cell x (dates op r t 15) o=(!(tick op r).c)
  next : dates op r t 16=dates op r t 15+1 ↔ (tick op r).c=true
  stored : Suffix x (t+32) o (word op (tick op r))

variable {x : Row} {t : Nat} {o : Int} {op : Bool} {r : Register}

theorem board (h : Suffix x t o (word op r)) : Board x o t op r := by
  have seg (i : Nat) (l : i<16) :
      Move x (site o 14 i) (dates op r t i) (dates op r t (i+1)) :=
    physical h (by omega) (allValid op r.a r.b r.c ⟨i,l⟩)
  obtain ⟨a,b,c,g,f⟩ := channels op r.a r.b r.c
  have gate : cell x (dates op r t 15) o=(!(tick op r).c) := by
    have e := track h 14 15 0
    rw [Int.natCast_zero,Int.add_zero] at e
    exact e.trans g
  refine ⟨seg,rfl,Nat.add_lt_add_left f t,?_,?_,?_,?_,gate,?_,period h⟩
  · exact (h 6).trans (pins op r.a r.b r.c).2.2.2.1
  · rw [show o+3=site o 14 11 by unfold site;omega]
    exact (read h (by decide : 11≤14)).trans a
  · rw [show o+2=site o 14 12 by unfold site;omega]
    exact (read h (by decide : 12≤14)).trans b
  · have e := read h (by decide : 14≤14)
    rw [show site o 14 14=o by unfold site;omega] at e
    exact e.trans c
  rw [(seg 15 (by decide)).immediate,show site o 14 15+1=o by unfold site;omega,gate]
  simp

theorem always (h : Suffix x 0 o (word op r)) (m : Nat) :
    Board x o (32*m) op (state op r m) := by
  apply board
  simpa using orbit h m

theorem execution (y : Row) (o : Int) (op : Bool) (r : Register) (m : Nat) :
    Board (install y o (word op r)) o (32*m) op (state op r m) :=
  always (load y o (word op r)) m

/-- The literal address choice changes both the write and the
immediate transfer. In the starting phase the two input switches
are genuinely single-site edits. -/
theorem switch (y : Row) (o : Int) (op c : Bool) :
    let x := install y o (0x14f00+64*(!op).toNat+c.toNat)
    let r : Register := ⟨false,false,c⟩
    (∀m,Board x o (32*m) op (state op r m)) ∧
      (dates op r 0 16=dates op r 0 15+1 ↔ (c ^^ (!op))=true) := by
  dsimp only
  rw [←idle]
  refine ⟨execution y o op ⟨false,false,c⟩,?_⟩
  have h := (execution y o op ⟨false,false,c⟩ 0).next
  simpa [state,tick,write] using h

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive

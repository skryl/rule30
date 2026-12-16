import Rule30.DoubleRelayBobbinTrackPulsePortArrival

/-! A pair of finite installations differing precisely at site 5. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse Packet
set_option Elab.async false

def stock (a : Bool) := 926851 + 16*a.toNat
def board (a : Bool) (east : Row) : Row := fun i =>
  if i≤0 then west 0 (-i).toNat
  else if i≤93 then (stock a).testBit (i-1).toNat else east i

def Seed (x : Row) (a : Bool) := Ready x ∧ Has x 1 93 (stock a)

theorem loaded (a : Bool) (east : Row) : Seed (board a east) a := by
  have w : Has (board a east) 1 93 (stock a) := by
    intro i l
    rw [board,if_neg (by omega),if_pos (by omega),show (1+↑i-1:Int).toNat=i by omega]
  refine ⟨⟨?_,?_⟩,w⟩
  · intro j
    rw [board,if_pos (by omega),Int.neg_neg,show (↑j:Int).toNat=j by omega]
  · rw [sample w (by decide)]
    cases a <;> rfl

theorem input (a : Bool) (east : Row) : board a east 5=a := by
  cases a <;> rfl

theorem exterior (a b : Bool) (east : Row) (i : Int) (l : i≠5) :
    board a east i=board b east i := by
  unfold board
  split
  · rfl
  split
  · exact (by decide +kernel : ∀p q : Bool,∀u : Fin 93,u.val≠4 →
      (stock p).testBit u.val=(stock q).testBit u.val)
      a b ⟨(i-1).toNat,by omega⟩ (show (i-1).toNat≠4 by omega)
  · rfl

variable {a : Bool} {x : Row}

theorem Seed.cell (s : Seed x a) : packet x=(if a then 19 else 3) := by
  rw [sample s.2 (by decide)]
  cases a <;> rfl

theorem Seed.mark (s : Seed x a) : PulsePort.mark x := by
  have u : PulsePort.mark (run x 0) := by
    rw [every s.1,run,offered,s.cell]
    cases a <;> simp
  exact u

theorem Seed.data (s : Seed x a) : gate (run x 3) a := by
  have w := offer (t:=0) s.1 s.mark
  change gate (run x 3) (event (packet x)) at w
  rw [s.cell,show event (if a then 19 else 3)=a by cases a <;> rfl] at w
  exact w

def trial (x : Row) (b : Bool) := set (run x 3) b
def payload (a b : Bool) := swap (roll 0 (stock a) 3) b

theorem Seed.normal (s : Seed x a) : trial x a=run x 3 := s.data.same

theorem Seed.after (s : Seed x a) (b : Bool) :
    gate (trial x b) b ∧ Has (trial x b) 1 90 (payload a b) := by
  refine ⟨s.data.replace b,switch (active s.2 (k:=0) ?_ 3 (by decide)) b⟩
  intro i
  rw [Nat.zero_add]
  exact time s.1 i

end Rule30.DoubleRelay.Bobbin.Track.PulsePort

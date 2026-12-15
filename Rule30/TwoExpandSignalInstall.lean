import Rule30.TwoExpandSignalBroadcast

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

/-- The same two periodic tails serve every script and all four verdict maps. -/
theorem taper (s : Switch) (r : Scripted) :
    Tailed (chain s r) (296+144*time s r) := by
  induction r with
  | nil =>
    have e : Tailed destination (296+144*0) := fun _ => rfl
    have a := add_command (add_command (add_command e (endpoint s.last)) s.first) .hold
    rwa [show 0+(cmd (endpoint s.last)).ticks+(cmd s.first).ticks+(cmd .hold).ticks
      =time s [] by
        rw [time,elapsed,Switch.time,show (cmd (endpoint s.last)).ticks=177 by
          cases s.last <;> rfl,show (cmd .hold).ticks=179 from rfl]
        omega] at a
  | cons a r ih =>
    rw [chain,show time s (a::r)=time s r+(cmd a).ticks by unfold time;rw [elapsed];omega]
    exact add_command ih a

def start (y : Tape) : Row := fun i =>
  if i≤0 then y (-i).toNat else if i≤13 then (87:Nat).testBit (i-1).toNat else false

theorem loaded (y : Tape) : Live (start y) 0 true y := by
  refine ⟨fun i => by simp [start],?_⟩
  have a : Center.Reverse.word (start y) 1 13=87 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i<13
    · rw [Center.word_bit _ _ h,start,if_neg (by omega : ¬(1:Int)+i≤0),
        if_pos (by omega : (1:Int)+i≤13),show ((1:Int)+i-1).toNat=i by omega]
    have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 87<2^13) p)]
  unfold In Center.Cycle.Member
  rw [Int.zero_add,a]
  decide +kernel

@[irreducible] def width (s : Switch) (r : Scripted) := 296+144*time s r

def install (s : List Bool → Switch) (p : List Bool → Scripted) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := 1-↑(width (s w) (p w))
  data w := List.ofFn fun i : Fin (width (s w) (p w)+13) =>
    start (chain (s w) (p w)) (1-↑(width (s w) (p w))+i.val)

theorem physical (s : List Bool → Switch) (p : List Bool → Scripted) (w : List Bool) :
    (install s p).row w=start (chain (s w) (p w)) := by
  funext i
  simp only [Encoding.row,install,List.length_ofFn]
  have l : 1≤width (s w) (p w) := by unfold width;omega
  split
  · rename_i h
    rw [Latched.left_at,←taper (s w) (p w)]
    simp only [start,if_pos (by omega : i≤0)]
    unfold width at *
    congr 1;omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  simp [Period.read,start,if_neg (by omega : ¬i≤0),if_neg (by omega : ¬i≤13)]

end Stop

end Rule30.Two.Expand.Signal

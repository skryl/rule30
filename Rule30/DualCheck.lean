import Rule30.DualPack

namespace Rule30.Twin.Dual.Pack
open RingScan RingScan.Carry Loop

def columns (a b : Nat) : Track :=
  let x := a ||| (ones ^^^ b)
  let y := a ^^^ b
  ⟨⟨x,x⟩,⟨y,ones ^^^ (a &&& b)⟩,⟨ones ^^^ y,x⟩⟩

def target (s : Pair) : Track := columns (selector (2*s.index)) (selector (2*s.index+1))

theorem desired (s : Pair) (f : Code) : (target s).sample f=next (applyCode f s) := by
  obtain ⟨a,b⟩ := selected s f
  simp only [target,columns,Track.sample,Lane.sample,Nat.testBit_and,
    Nat.testBit_or,Nat.testBit_xor,all_bits,a,b]
  rcases applyCode f s with ⟨x,y⟩
  cases x <;> cases y <;> rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem checked (s : Pair) (q : Triple) :
    (run s q 30).fix=⟨initial done,target s⟩ := by
  rcases s with ⟨a,b⟩
  rcases q with ⟨x,y,z⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide +kernel

theorem word_step (s : Pair) (f : Code) (q : Triple) :
    walks (current s) (word f) 30=done ∧
    walks q (output (current s) (word f)) 30=next (applyCode f s) := by
  have h := checked s q
  have a := congrArg (fun v => v.lower.sample f) h
  have b := congrArg (fun v => v.upper.sample f) h
  simp only [Stack.fix,fixed,lower,start] at a
  simp only [Stack.fix,fixed,upper,desired] at b
  exact ⟨a,b⟩

end Rule30.Twin.Dual.Pack

import Rule30.BobbinLogicReturnCutSensor

/-! Composition of phase sensors. Four independent values per row
can be programmed, with the fifth balancing that row modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
open Action (act rep)
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Table := Digit → Digit → Digit

def charge (i j m : Digit) := rep (packet i j) m.val

theorem charged (i j a q z m : Digit) : act (charge i j m) [a,q,z]=
    [a,q,z + m * (if a=i then edge j q else 0)] := by
  have step (n : Nat) : act (rep (packet i j) n) [a,q,z]=
      [a,q,z + phase n * (if a=i then edge j q else 0)] := by
    induction n with
    | zero =>
      rw [rep,Action.none]
      exact congrArg (fun x => [a,q,x])
        ((show ∀z d : Digit,z=z+phase 0*d by decide) _ _)
    | succ n ih =>
      rw [Action.rep.back,Action.append,ih,sense,phase.add]
      exact congrArg (fun x => [a,q,x])
        ((show ∀z m d : Digit,z+m*d+d=z+(m+1)*d by decide) _ _ _)
  unfold charge
  simpa only [show phase m.val=m by decide +revert] using step m.val

def line (i : Digit) (f : Digit → Digit) :=
  charge i 0 (f 0) ++ charge i 1 (f 0+f 1) ++
  charge i 2 (f 0+f 1+f 2) ++ charge i 3 (f 0+f 1+f 2+f 3)

def complete (f : Digit → Digit) (q : Digit) : Digit :=
  if q=4 then 0-(f 0+f 1+f 2+f 3) else f q

theorem choices (q : Digit) : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by decide +revert

theorem added (i a q z : Digit) (f : Digit → Digit) :
    act (line i f) [a,q,z]=[a,q,z+(if a=i then complete f q else 0)] := by
  have add0 : ∀d : Digit,d+0=d := by decide
  have mul0 : ∀d : Digit,d*0=0 := by decide
  have mul1 : ∀d : Digit,d*1=d := by decide
  have cancel : ∀z x y : Digit,z+(0-x)+(x+y)=z+y := by decide
  have final : ∀z x : Digit,z+x*4=z+(0-x) := by decide
  simp only [line,Action.append,charged]
  by_cases e : a=i
  · simp only [if_pos e]
    rcases choices q with rfl|rfl|rfl|rfl|rfl <;>
      simp +decide only [complete,edge,show (0:Digit)+1=1 from rfl,show (1:Digit)+1=2 from rfl,
        show (2:Digit)+1=3 from rfl,show (3:Digit)+1=4 from rfl,
        reduceCtorEq,ite_true,ite_false,↓reduceIte,mul0,mul1,add0,cancel,final]
  · simp only [if_neg e,mul0,add0]

def program (f : Table) : Tape :=
  line 0 (f 0) ++ line 1 (f 1) ++ line 2 (f 2) ++ line 3 (f 3) ++ line 4 (f 4)

theorem load (a q z : Digit) (f : Table) :
    act (program f) [a,q,z]=[a,q,z+complete (f a) q] := by
  have add0 : ∀d : Digit,d+0=d := by decide
  simp only [program,Action.append,added]
  rcases choices a with rfl|rfl|rfl|rfl|rfl <;>
    simp [add0]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor

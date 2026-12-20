import Rule30.BobbinLogicBranchRows
import Rule30.BobbinLogicReturnCallsBus

/-! Boolean arithmetic inside the five-rule Bobbin phase action.
At a history x, a bit is a word that fixes x and adds the bit to the
next write phase. A double commutator computes AND at x ++ [0].
No condition is imposed on the other histories or later phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
open Action (act inv shift)
open Branch (comm)
set_option Elab.async false

def bit (b : Bool) : Digit := if b then 1 else 0

def Signal (x w : Tape) (d : Digit) : Prop :=
  ∀ p : Digit, act w (x ++ [p]) = x ++ [p+d]

def lamp (p : Digit) : Digit := if p=2 then 1 else 0

def gate (h : Nat) (a b v : Tape) := comm h a (comm h b v)

variable {x a b v : Tape} {d : Digit} {h : Nat}

theorem undo {s t : Tape} (e : act a s=t) (l : s.length=h) :
    act (inv h a) t=s := by
  rw [←e,←Action.append]
  exact (Action.inverse a s h l).1

theorem Signal.add {e : Digit} (u : Signal x a d) (w : Signal x b e) :
    Signal x (a++b) (d+e) := by
  intro p
  rw [Action.append,u p,w]
  rw [(show ∀p d e : Digit, p+d+e=p+(d+e) by decide) p d e]

theorem Signal.neg (u : Signal x a d) (l : x.length+1=h) :
    Signal x (inv h a) (0-d) := by
  intro p
  have f := u (p+(0-d))
  rw [(show ∀p d : Digit, p+(0-d)+d=p by decide) p d] at f
  exact undo f (by simp [l])

/-- The local difference law cancels every unknown deeper action of a. -/
theorem diff (u : Signal x a d) {f : Digit → Digit}
    (w : ∀ r, Signal (x++[r]) v (f r)) (l : x.length+2=h) (r : Digit) :
    Signal (x++[r]) (comm h a v) (f (r+d) - f r) := by
  intro p
  let z := shift a (x++[r])
  have up (q : Digit) :
      act a (x++[r]++[q])=x++[r+d]++[q+z] := by
    rw [Action.last,u]
  have down := undo (up (p+f (r+d))) (show (x++[r]++[p+f (r+d)]).length=h by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega)
  have erase := w r (p+(f (r+d)-f r))
  rw [(show ∀p k m : Digit,p+(k-m)+m=p+k by decide) p _ _] at erase
  rw [comm,Action.append,Action.append,Action.append,up,w (r+d),
      (show ∀p k m : Digit,p+k+m=p+m+k by decide) p z _,down]
  apply undo erase
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem gate_ok {i j : Bool} (u : Signal x a (bit i)) (w : Signal x b (bit j))
    (light : ∀ r, Signal (x++[r]) v (lamp r)) (l : x.length+2=h) :
    Signal (x++[0]) (gate h a b v) (bit (i && j)) := by
  have g := diff (f:=fun r => lamp (r+bit j) - lamp r) u (diff w light l) l 0
  have e : lamp (0+bit i+bit j)-lamp (0+bit i) - (lamp (0+bit j)-lamp 0) =
      bit (i && j) := by cases i <;> cases j <;> rfl
  rw [e] at g
  exact g

theorem flip_ok {i : Bool} (u : Signal x a (bit i)) (v : Signal x b 1)
    (l : x.length+1=h) : Signal x (inv h a++b) (bit (!i)) := by
  rw [show bit (!i)=0-bit i+1 by cases i <;> rfl]
  exact (u.neg l).add v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query

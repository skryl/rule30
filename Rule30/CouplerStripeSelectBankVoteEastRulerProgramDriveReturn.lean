import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveBoard
import Rule30.CouplerStripeSwitchRegisterRight

/-! Reading a fixed number of ticks before a return. The inverse
calculation here is a proof about earlier cells of the same forward
orbit. It is never an intervention or an operation of the machine. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Cycle)
attribute [local irreducible] cell Switch.Register.right

structure Pin where
  here : Bool
  either : Bool
  deriving DecidableEq

def pin (x : Row) (t : Nat) (o : Int) : Pin :=
  ⟨cell x t o,cell x t o || cell x t (o+1)⟩

def extend (b : Bool) (p : Pin) : Pin :=
  let u := b ^^ p.either
  ⟨u,u || p.here⟩

theorem pinStep (x : Row) (t : Nat) (o : Int) :
    pin x t (o-1)=extend (cell x (t+1) (o-1)) (pin x t o) := by
  rw [update,Int.sub_add_cancel,show o-1+2=o+1 by omega]
  simp only [pin,extend,Int.sub_add_cancel,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def history (x : Row) (o : Int) (t : Nat) : Nat → List Pin
  | 0 => []
  | n+1 => pin x (t-1) o :: history x o (t-1) n

def push (b : Bool) : List Pin → List Pin
  | [] => []
  | s::ss =>
    let r := extend b s
    r :: push r.here ss

variable {n t : Nat} {o : Int} {x : Row}

theorem next (x : Row) (o : Int) (l : n≤t) :
    history x (o-1) t n=push (cell x t (o-1)) (history x o t n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [history,history,push,ih (by omega)]
    have z := pinStep x (t-1) o
    rw [show t-1+1=t by omega] at z
    rw [←z]
    rfl

def sample (h : List Pin) (k : Nat) := (h[k]?.getD ⟨false,false⟩).here

theorem earlier (x : Row) (o : Int) (t : Nat) {k : Nat} (l : k<n) :
    sample (history x o t n) k=cell x (t-(k+1)) o := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [show t-(k+1+1)=t-1-(k+1) by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ l)

def scan (s : List Pin) (w : List Bool) := w.foldl (fun p b => push b p) s

/-- The first bit is one site west of o. -/
def Fits (x : Row) (t : Nat) (o : Int) (w : List Bool) :=
  ∀j : Nat, ∀l : j<w.length,cell x t (o-1-↑j)=w[j]

variable {w u : List Bool}

theorem Fits.take (h : Fits x t o w) (k : Nat) : Fits x t o (w.take k) := by
  intro j l
  rw [List.length_take] at l
  rw [List.getElem_take]
  exact h _ (by omega)

theorem Fits.head (h : Fits x t o (w++u)) : Fits x t o w := by
  intro j l
  have z := h j (by simp only [List.length_append];omega)
  rwa [List.getElem_append_left l] at z

theorem Fits.rest (h : Fits x t o (w++u)) : Fits x t (o-↑w.length) u := by
  intro j l
  have g := h (w.length+j) (by simp [l])
  rw [List.getElem_append_right (by omega),
    show o-1-↑(w.length+j:Nat)=o-↑w.length-1-↑j by omega] at g
  simpa only [Nat.add_sub_cancel_left] using g

theorem path (h : Fits x t o w) (l : n≤t) :
    history x (o-↑w.length) t n=scan (history x o t n) w := by
  induction w generalizing o with
  | nil => simp [scan]
  | cons b w ih =>
    have s : Fits x t o ([b]++w) := h
    have r := ih s.rest
    have z := h 0 (by simp)
    simp only [Int.natCast_zero,Int.sub_zero,List.getElem_cons_zero] at z
    rw [show o-↑(b::w).length=o-↑[b].length-↑w.length by simp;omega,r]
    rw [List.length_singleton,Int.natCast_one,next x o l,z]
    rfl

theorem tap (h : Fits x t o w) (l : n≤t) (j k : Nat) (lj : j<w.length) (lk : k<n) :
    cell x (t-(k+1)) (o-1-↑j)=sample (scan (history x o t n) (w.take (j+1))) k := by
  rw [←path (h.take (j+1)) l,earlier _ _ _ lk,List.length_take,
    show o-↑(min (j+1) w.length)=o-1-↑j by omega]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return

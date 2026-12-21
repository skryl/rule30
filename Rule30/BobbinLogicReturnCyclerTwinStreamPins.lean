import Rule30.BobbinLogicReturnCyclerTwinStreamDelay

/-! In a fixed input width, each of the two physical fields at a
given position is selected by that input bit alone. The five-bit
slots and the padding below are literal binary queue entries. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def pad (n : Nat) : Word := List.replicate (5*n) false

def pin (n : Nat) (f : Bool → Tape) (b : Bool) : Word :=
  Energy.literal 0 (Drift.deposit n (f b))++pad (Drift.deposit n (f (!b))).length

def pieces (e : Tape) : Nat → Word → Word
  | n,[] => Energy.literal 0 (Drift.deposit n e)
  | n,b::w => pin n firstField b++pieces e (n+5) w++pin n lastField b

def install (e : Tape) (v w : Word) : Word :=
  Energy.literal 0 (bank v)++pieces e 0 w

theorem joinScan {x y : Word} {a b : Tape} (h : scan 0 x=⟨0,a⟩) (g : scan 0 y=⟨0,b⟩) :
    scan 0 (x++y)=⟨0,a++b⟩ := by
  rw [scan.append,h]
  exact congrArg (pre a) g

theorem silentPad (n : Nat) : scan 0 (pad n)=⟨0,[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show pad (n+1)=pad n++pad 1 by
      rw [pad,pad,pad,List.replicate_append_replicate,Nat.mul_succ]]
    exact joinScan ih (show scan 0 (pad 1)=⟨0,[]⟩ from rfl)

theorem pinScan (n : Nat) (f : Bool → Tape) (b : Bool) :
    scan 0 (pin n f b)=⟨0,Drift.deposit n (f b)⟩ := by
  rw [pin,joinScan (Energy.install _ _) (silentPad _),List.append_nil]

theorem samePin (n : Nat) (f : Bool → Tape) (b : Bool) :
    (pin n f b).length=(pin n f false).length := by
  cases b
  · rfl
  · simp only [pin,List.length_append,Energy.size,pad,List.length_replicate,
      Bool.not_true,Bool.not_false]
    omega

theorem scanPieces (e : Tape) (n : Nat) (w : Word) :
    scan 0 (pieces e n w)=⟨0,delayed e n w⟩ := by
  induction w generalizing n with
  | nil => exact Energy.install _ _
  | cons b w ih =>
    exact joinScan (joinScan (pinScan _ _ _) (ih _)) (pinScan _ _ _)

theorem scanInput (e : Tape) (v w : Word) :
    scan 0 (install e v w)=⟨0,bank v++delayed e 0 w⟩ :=
  joinScan (Energy.install _ _) (scanPieces _ _ _)

theorem observe (e : Tape) (v w z : Word) :
    let x := install e v (w++z)
    ∃t, Ready e z t ∧ read x (stamp x (5*w.length))=⟨0,bank (run v w)++t⟩ := by
  dsimp only
  obtain ⟨t,j,g⟩ := (available e (w++z)).prefix v
  refine ⟨t,j,?_⟩
  rw [Fifo.exact,scanInput,g]

theorem endAt (e : Tape) (v w : Word) :
    let x := install e v w
    read x (stamp x (5*w.length))=⟨0,bank (run v w)++e⟩ := by
  dsimp only
  rw [Fifo.exact,scanInput,(available e w).finish v]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream

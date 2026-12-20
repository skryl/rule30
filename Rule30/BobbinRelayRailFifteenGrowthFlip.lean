import Rule30.BobbinRelayRailFifteenGrowthLoop
import Rule30.BobbinRelayRailFifteenBranchPickFlip

/-! A hidden bit at the end of the train changes on every return.
The same 42 cells work for both values and every incoming count. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

variable {x : Tape} {i n : Nat} {b : Bool}

theorem flipTable (b : Bool) :
    check 42 0x3cbddbee1df (lead++Flip.mark (!b)) 2 (Flip.mark b)=true := by
  cases b <;> decide +kernel

theorem flipPass (h : At x n (Flip.line b i)) (w : Window x n 42 body) :
    At x (n+42) (lead++Flip.line (!b) i) := by
  induction i generalizing x with
  | zero => exact sound (w:=0x3cbddbee1df) h w (flipTable b)
  | succ i ih =>
    obtain ⟨p,t⟩ := Flip.extra h
    have e : At x (n+42) wing := (w.sweep p).trans table.2.2.1
    exact e.extend (b:=lead++Flip.line (!b) i) (ih t (w.cycle p table.2.2.2.1))

theorem flipAcross (h : At x n (Flip.incoming b i)) (w : Window x n 42 start) :
    At x (n+42) (hot::(lead++Flip.line (!b) i)) := by
  have p : At x n [cold] := List.singleton_inj.mpr (Flip.head h).1
  have a : At x (n+42) [hot] := (w.sweep p).trans table.1
  have z := w.send
  rw [(Flip.head h).1] at z
  have v : Window (passes x 1) n 42 body := fun j hj => (z j hj).trans (table.2.1 ⟨j,hj⟩)
  exact a.extend (b:=lead++Flip.line (!b) i) (flipPass (Flip.head h).2 v)

theorem flipGrowth (h : At x (n+2) (Flip.incoming b i)) (w : Window x (n+2) 42 start) :
    At (steps x 28) (n+44) (Flip.incoming (!b) (i+2)) := by
  have z : At (steps x 28) (n+44) (past 28) := backwards w (Nat.le_refl _)
  apply z.extend (b:=hot::(lead++Flip.line (!b) i))
  rw [show (past 28).length=28 by rfl,reverse_cancel]
  exact flipAcross h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth

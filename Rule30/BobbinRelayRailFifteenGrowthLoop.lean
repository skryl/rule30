import Rule30.BobbinRelayRailFifteenGrowthCone

/-!
Growing the count at both ends of a pulse train. The suffix contributes
two inverse-scan trits. The forward cone contributes another 28.
Together they make exactly two more periods and keep the cold control.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def body : Tape := (0x3cbddbee1df : Nat).testBit
def lead : Trace := [warm,hot]
def wing : Trace := [warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot]

theorem table :
    (walk [cold] start 42=[hot]) ∧
    (∀ j : Fin 42,send cold start j.val=body j.val) ∧
    (walk Pick.pulse body 42=wing) ∧
    (∀ j : Fin 42,fillTrace Pick.pulse body j.val=body j.val) ∧
    (check 42 0x3cbddbee1df (lead++mark) 2 mark=true) := by
  decide +kernel

variable {x : Tape} {i n : Nat}

theorem forward (h : At x n (line i)) (w : Window x n 42 body) :
    At x (n+42) (lead++line i) := by
  induction i generalizing x with
  | zero => exact sound (w:=0x3cbddbee1df) h w table.2.2.2.2
  | succ i ih =>
    obtain ⟨p,t⟩ := extra h
    have e : At x (n+42) wing := (w.sweep p).trans table.2.2.1
    exact e.extend (b:=lead++line i) (ih t (w.cycle p table.2.2.2.1))

theorem across (h : At x n (incoming false i)) (w : Window x n 42 start) :
    At x (n+42) (hot::(lead++line i)) := by
  have p : At x n [cold] := List.singleton_inj.mpr (Short.head h).1
  have a : At x (n+42) [hot] := (w.sweep p).trans table.1
  have z := w.send
  rw [show state x n=cold from (Short.head h).1] at z
  have b : Window (passes x 1) n 42 body := fun j hj => (z j hj).trans (table.2.1 ⟨j,hj⟩)
  exact a.extend (b:=lead++line i) (forward (Short.head h).2 b)

theorem grow (h : At x (n+2) (incoming false i)) (w : Window x (n+2) 42 start) :
    At (steps x 28) (n+44) (incoming false (i+2)) := by
  have z : At (steps x 28) (n+44) (past 28) := backwards w (Nat.le_refl _)
  apply z.extend (b:=hot::(lead++line i))
  rw [show (past 28).length=28 by rfl,reverse_cancel]
  exact across h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth

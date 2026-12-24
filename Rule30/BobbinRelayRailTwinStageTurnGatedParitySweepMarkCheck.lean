import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkEarly

/-!
The second detector reacts to the marked bit and sees no spurious earlier mismatch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def choose (y f : Tape) : Option Nat :=
  let i := seek f y 4
  if f i=y i then none else some i

variable {y f : Tape} {i : Nat}

theorem noHit (h : ∀i<5,f i=y i) : choose y f=none := by
  have v := (scanning f y 4).1
  exact if_pos (h _ (by omega : seek f y 4<5))

theorem hit (l : i<5) (h : ∀j<i,f j=y j) (d : f i≠y i) :
    choose y f=some i := by
  obtain ⟨_,g,z⟩ := scanning f y 4
  have w : f (seek f y 4)≠y (seek f y 4) := by
    intro e
    have u := z e
    rw [u] at e g
    apply d
    by_cases k : i=4
    · rw [k];exact e
    exact g i (by omega)
  have t : seek f y 4=i := Split.only (x:=f) (y:=y) ⟨g,w⟩ ⟨h,d⟩
  exact (if_neg w).trans (congrArg some t)

theorem after (h : ∀j<i,f j=y j) {k : Nat} (u : choose y f=some k) : i≤k := by
  unfold choose at u
  dsimp only at u
  split at u
  · contradiction
  next e =>
    cases u
    exact Nat.le_of_not_gt fun t => e (h _ t)

def field (x : Row) (w : Nat) := Sweep.window x (sight w) (shift (sight w))

theorem view (x : Row) (w j : Nat) (l : j<5) :
    field x w j=layer x (sight w) (ray w+j) := by
  rw [field,Sweep.window,Nat.mod_eq_of_lt l,origin,
    show site (sight w) (ray w)-↑j=site (sight w) (ray w+j) by unfold site;omega]
  rfl

theorem prior {x : Row} (b : Base x) {F : Nat} (w : Nat) (l : ray w+4<F) :
    choose (code (min w 10)).testBit (field (change x F) w)=none := by
  apply noHit
  intro j e
  rw [view _ _ _ e,lower _ _ (by omega),prelude b _ _ e]

theorem take {x : Row} (b : Base x) (w : Nat) (l : i<5) :
    choose (code (min w 10)).testBit (field (change x (ray w+i)) w)=some i := by
  apply hit l
  · intro j e
    rw [view _ _ _ (by omega),lower _ _ (by omega),prelude b _ _ (by omega)]
  rw [view _ _ _ l,differs,prelude b _ _ l]
  cases (code (min w 10)).testBit i <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark

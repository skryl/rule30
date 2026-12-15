import Rule30.DoubleTapePentTable

/-!
A stationary return modifies the next unread tape bit. The data bit
is initially at −4, immediately behind a low separator. In one tick
the returning phase toggles or preserves this bit, now at −3. All
remaining cells farther west take prescribed values independently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
open Two.Feedback Control Routing Routing.Op Ruler
set_option Elab.async false

def phase (q : Bool) : State := if q then 1 else 0
def Signal (x : Row) (q : Bool) := x (-2)=q ∧ x (-1)=true
def packet (q : Bool) : State := if q then 3 else 2

/-- Inverse of one tick on the lower tape, with two fixed boundary bits. -/
def bit (d : Bool) (y : Row) : Nat → Bool
  | 0 => false
  | 1 => d
  | n+2 => y (-2-↑n) ^^ (bit d y (n+1) || bit d y n)

def load (d : Bool) (y : Row) : Row := fun i => bit d y (-i-1).toNat

variable {x y z : Row} {q d b : Bool} {n : Nat}

theorem load.pins (d : Bool) (p : Pins x n y) : Pins (load d x) (1+n) (load d y) := by
  have eq (i : Nat) (l : i≤n) : bit d x i=bit d y i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      match i with
      | 0 | 1 => rfl
      | k+2 =>
        rw [bit,bit,p _ (by omega) (by omega),ih (k+1) (by omega) (by omega),
          ih k (by omega) (by omega)]
  exact fun _ _ _ => eq _ (by omega)

theorem place (l : Down x (load d y)) (n : Nat) : x (-3-↑n)=bit d y n := by
  have g := l (-1-↑n) (by omega)
  rwa [shift,load,show -1-↑n+ -2= -3-↑n by omega,
    show (-(-1-↑n:Int)-1).toNat=n by omega] at g

theorem pair (l : Down x (load d y)) : x (-3)=false ∧ x (-4)=d :=
  ⟨place l 0,place l 1⟩

theorem preserved (l : Down x (load d y)) (j : Int) (hj : j< -1) :
    shift (run x 1) (-2) j=y j := by
  let k := (-j-2).toNat
  have g : j= -2-↑k := by unfold k;omega
  rw [shift,run,Rule30.step,run,show j+ -2-1= -3-↑(k+2:Nat) by omega,
    show j+ -2+1= -3-↑k by omega, show j+ -2= -3-↑(k+1:Nat) by omega,
    place l,place l,place l,bit,←g]
  rw [localRule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem at_phase (m : Mode x (phase q)) : Signal x q := by
  have a := m.now
  cases q
  · exact ⟨a 0 (by decide),a 1 (by decide)⟩
  exact ⟨a 0 (by decide),a 1 (by decide)⟩

theorem written (l : Down x (load d y)) (m : Signal x q) :
    run x 1 (-3)=(d ^^ q) := by
  change (x (-4) ^^ (x (-3) || x (-2)))=_
  rw [(pair l).1,(pair l).2,m.1,Bool.false_or]

theorem above (l : Down x (load d y)) (m : Signal x q) :
    run x 1 (-2)=true := by
  change (x (-3) ^^ (x (-2) || x (-1)))=_
  rw [(pair l).1,m.2,Bool.or_true];rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite

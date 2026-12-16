import Rule30.DoubleRelayBobbinTrackPulseGapWall

/-! On a high control column any five-cell window settles at its first
two sites within nine updates. On a gate window site one is forced
low after six updates, permitting an optional second pulse. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
open ForwardLoom.B75.Pulse (packet bits nextBit changed change bound)
set_option Elab.async false

def mask (g : Bool) (i : Nat) : Nat :=
  let a : List Nat :=
    if g then [0x11111111,0xa282a082,0x05154115,0xe2c6a446,0x44554455,
      0xc6c68446,0x44454445,0x46460446,0x44444444,0x44440444]
    else [0xffffffff,0xf7d7f5d7,0xe7d7e5d7,0xe7d7e557,0xe6d7e457,
      0xc6d7c457,0xc6c7c447,0x46474447,0x46464446,0x44444444]
  a[i]!

def Valid (g : Bool) (i : Nat) (x : Row) :=
  (mask g i).testBit (packet x)=true

set_option maxHeartbeats 6000000 in
theorem closed : ∀g : Bool,∀i : Fin 9,∀s : Fin 32,∀r : Bool,
    (mask g i.val).testBit s.val=true →
      (mask g (i.val+1)).testBit (changed s.val true r)=true := by
  decide +kernel

variable {x : Row} {g : Bool} {i : Nat}

theorem Valid.next (v : Valid g i x) (l : i<9) (c : x 0=true) :
    Valid g (i+1) (step x) := by
  rw [Valid,change,c]
  exact closed g ⟨_,l⟩ ⟨_,bound _⟩ _ v

theorem any (x : Row) : Valid false 0 x :=
  (by decide +kernel : ∀s : Fin 32,(mask false 0).testBit s.val=true) ⟨_,bound _⟩

theorem start (u : x 1=false ∧ x 2=false) : Valid true 0 x := by
  rw [Valid,packet,u.1,u.2]
  exact (by decide +kernel : ∀a b c : Bool,
    (mask true 0).testBit (bits false false a b c)=true) _ _ _

theorem pass (v : Valid true 6 x) : x 1=false := by
  rw [←ForwardLoom.B75.Pulse.low x]
  exact (by decide +kernel : ∀s : Fin 32,
    (mask true 6).testBit s.val=true → s.val.testBit 0=false) ⟨_,bound _⟩ v

theorem finish (v : Valid false 9 x) : Idle x := by
  rw [Idle,←ForwardLoom.B75.Pulse.low x,←nextBit x]
  exact (by decide +kernel : ∀s : Fin 32,
    (mask false 9).testBit s.val=true →
      s.val.testBit 0=false ∧ s.val.testBit 1=true) ⟨_,bound _⟩ v

variable {p : Plan} {X : Nat → Row} {j : Nat}

theorem Follows.window (q : p.Follows X) (v : Valid g 0 (X j)) (k : Nat) (l : k≤9)
    (hi : ∀s,j≤s → s<j+k → X s 0=true)
    (free : ∀s,j<s → s<j+k → ¬p.port s) :
    ∀i,i<k → Valid g i (X (j+i)) := by
  intro i
  induction i with
  | zero => exact fun _ => v
  | succ i ih =>
    intro e
    have a := (ih (by omega)).next (by omega) (hi _ (by omega) (by omega))
    have z := q.near (j+i) (free _ (by omega) (by omega))
    rw [Nat.add_succ j i,Valid,packet,z 1 (by decide),z 2 (by decide),z 3 (by decide),
      z 4 (by decide),z 5 (by decide)]
    exact a

theorem Follows.reset (q : p.Follows X)
    (hi : ∀s,j≤s → s<j+9 → X s 0=true)
    (free : ∀s,j<s → s<j+9 → ¬p.port s) : Idle (X (j+9)) := by
  have v := q.window (any (X j)) 9 (by decide) hi free 8 (by decide)
  have z := finish (v.next (by decide) (hi _ (by omega) (by omega)))
  rw [Idle,show j+9=j+8+1 by omega,q.lower _ _ (by decide),q.lower _ 2 (by decide)]
  exact z

theorem Follows.six (q : p.Follows X) (v : X j 1=false ∧ X j 2=false)
    (hi : ∀s,j≤s → s<j+6 → X s 0=true)
    (free : ∀s,j<s → s<j+6 → ¬p.port s) : X (j+6) 1=false := by
  have a := q.window (start v) 6 (by decide) hi free 5 (by decide)
  have z := pass (a.next (by decide) (hi _ (by omega) (by omega)))
  rw [show j+6=j+5+1 by omega,q.lower _ 1 (by decide)]
  exact z

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan

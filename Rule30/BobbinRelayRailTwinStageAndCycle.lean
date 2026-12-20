import Rule30.BobbinRelayRailTwinStageAndRun

/-!
The AND drives the live zero circuit indefinitely. All inputs share
one stock and one eventual spatial period. The first contact uses one
ordinary tick. Further rear reads use the inverse schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def loaded (a : Bool) (k j : Nat) :=
  supply k j (fillTrace (Flip.Reset.pulses (Zero.baseline k j)) (Signal.material a k j))
def input (a p q : Bool) (k j : Nat) := start a p q (loaded a k j)
def attempt (a p q v : Bool) (k j : Nat) := test a p q v (loaded a k j)
def port (k j r : Nat) := endPort k j + Signal.span k j*r
def spent (k j r : Nat) := Zero.cost k j + Signal.cost k j*r
def count (v : Bool) (k : Nat) : Nat → Nat
  | 0 => Signal.choose v k
  | r+1 => Zero.result k (count v k r)

theorem ready (a p q v : Bool) (k j : Nat) :
    let y := attempt a p q v k j
    At (passes y (Zero.cost k j)) (endPort k j) (Short.line (Signal.choose v k)) ∧
    drop (passes y (Zero.cost k j)) (endPort k j)=Signal.material a k j := by
  obtain ⟨g,d⟩ := route a p q v k j
    (fillTrace (Flip.Reset.pulses (Zero.baseline k j)) (Signal.material a k j))
  have h := Zero.trim g.backward
  have e : Turn.back (!v) k j=Signal.choose v k+Zero.baseline k j := by
    cases v <;> simp [Signal.choose,Zero.baseline,Turn.back,rate] <;> omega
  rw [e,Flip.Reset.includePulses] at h
  obtain ⟨u,t⟩ := At.take h
  unfold At at u
  rw [Flip.Reset.lengths] at u t
  have f := restore _ u d
  have r : 15*Zero.baseline k j=13+Zero.cost k j := by
    unfold Zero.cost Zero.baseline Turn.back;omega
  rw [r,passes_add,reverse_cancel] at t f
  rw [Flip.common] at t
  exact ⟨(At.take t).1,f⟩

theorem loop (a p q v : Bool) (k j r : Nat) :
    let y := attempt a p q v k j
    At (passes y (spent k j r)) (port k j r) (Short.line (count v k r)) ∧
    drop (passes y (spent k j r)) (port k j r)=Signal.material a k j := by
  induction r with
  | zero => exact ready a p q v k j
  | succ r ih =>
    have h := Signal.execute ih.1 (ih.2.trans (Signal.expose a k j))
    rw [show spent k j (r+1)=spent k j r+Signal.cost k j by unfold spent;rw [Nat.mul_succ];omega,
      show port k j (r+1)=port k j r+Signal.span k j by unfold port;rw [Nat.mul_succ];omega,
      count]
    dsimp only
    rw [passes_add]
    exact h

theorem ordinary_return (a p q : Bool) (k j r : Nat) :
    let y := passes (input a p q k j) (spent k j r-1)
    At y (port k j r) (Short.line (count (p && q) k r)) ∧
    drop y (port k j r)=Signal.material a k j := by
  have h := loop a p q (p && q) k j r
  have e : spent k j r=1+(spent k j r-1) := by
    unfold spent Zero.cost Zero.baseline Turn.back;omega
  dsimp only [attempt] at h
  rw [ordinary,e,passes_add,reverse_cancel] at h
  exact h

theorem common (a : Bool) (k j : Nat) :
    ∃m l,0<l ∧ ∀ p q,Repeats (input a p q k j) m l := by
  obtain ⟨m,l,hl,e⟩ := Signal.common a k j
  let d := spent k j 0-1
  let u := port k j 0
  refine ⟨u+m+2*d,l,hl,?_⟩
  intro p q i hi
  let x := input a p q k j
  have r : drop (passes x d) u=Signal.material a k j := (ordinary_return a p q k j 0).2
  have g : drop (Signal.initial a true k j) 26=Signal.material a k j := Rec.tail _ _ _
  change x (i+l)=x i
  rw [←cancel x d]
  apply Rec.window _ _ _ _ (by omega)
  intro t _ ht
  have b := e true (26+(t-u)) (by omega)
  rw [Nat.add_assoc] at b
  change drop (Signal.initial a true k j) 26 (t-u+l)=drop (Signal.initial a true k j) 26 (t-u) at b
  rw [g,←r,drop,drop,←Nat.add_assoc,Nat.add_sub_of_le (by omega : u≤t)] at b
  exact b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate

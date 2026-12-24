import Rule30.BobbinRelayRailTwinStageTurnGatedParityEpoch

/-!
The half adder, its NAND successor and the common-date boundary switch
are all cells of the same forward physical trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {b : Bool} {f : Program} {k : Nat}

theorem gateRow (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    let p := odd r
    let m := (result b f k).b
    let y := initial b f k
    let z : Int := ↑(time r+28)-↑(cut k)-36
    Rule30.run y (time r+28) z=(p || m) ∧
    Rule30.run y (time r+28) (z+1)=carry p m ∧
    Rule30.run y (time r+28) (z+2)=(p ^^ m) ∧
    Rule30.run y (time r+28) (z+3)=(p ^^ m) ∧
    Rule30.run y (time r+29) (z+2)=(!(p && m)) := by
  obtain ⟨_,_,⟨u,v,w,z⟩,h,_⟩ := gates (arrival l)
  dsimp only [initial]
  rw [←steps_add] at u v w z h
  rw [←actual] at u v w z h
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine Eq.trans ?_ z; congr 1; omega
  · refine Eq.trans ?_ w; congr 1; omega
  · refine Eq.trans ?_ v; congr 1; omega
  · refine Eq.trans ?_ u; congr 1; omega
  refine Eq.trans ?_ h; congr 1; omega

theorem junction (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    Junction (Rule30.run (initial b f k) (date r)) (address k r)
      (carry (odd r) (result b f k).b) := by
  obtain ⟨u,v,w⟩ := head (arrival l)
  have h := sealed (arrival l)
  unfold tail drop at h
  rw [←steps_add,←stamp] at u v w h
  rw [←actual] at u v w
  dsimp only [initial,address]
  refine ⟨?_,?_,?_,?_⟩
  · intro z g
    let j := (↑(date (count b f k))-↑(cut k)-z).toNat
    have e := h j (by unfold j;omega)
    rw [←actual,show (↑(date (count b f k)):Int)-↑(cut k+j)=z by unfold j;omega] at e
    rw [e,stripe]
    have p := parity (count b f k) k
    unfold address at p
    simp only [Bool.toNat_true]
    unfold j
    by_cases a : z%2=0
    · rw [decide_eq_true a,decide_eq_true (by omega)]
    rw [decide_eq_false a,decide_eq_false (by omega)]
  · refine Eq.trans ?_ w; congr 1; omega
  · refine Eq.trans ?_ v; congr 1; omega
  refine Eq.trans ?_ u; congr 1; omega

def Switch (y : Row) (t : Nat) (a : Int) (s : Bool) :=
  Junction (Rule30.run y t) a s ∧
  Fork (Rule30.run y (t+1)) a s ∧
  Calm (Rule30.run y (t+2)) a ∧
  Rule30.run y (t+2) a=(!s) ∧
  (Calm (Rule30.run y (t+2)) (a+1) ↔ s=false)

theorem transfer (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    Switch (initial b f k) (date r) (address k r) (carry (odd r) (result b f k).b) :=
  ⟨junction l,repair (parity _ _) (junction l)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity

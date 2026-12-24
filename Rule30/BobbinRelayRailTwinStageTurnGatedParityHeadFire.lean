import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadDelay

/-!
The first local code itself forces its delay, including when the remaining word is arbitrary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def face (y : Row) (z : Int) : Tape := fun i => y (z+↑i)

def Fire (x : Row) (t : Nat) (z : Int) (d : Nat) :=
  (∀r<d,Edge (Rule30.run x (t+r)) z ∧
          ¬ Junction (Rule30.run x (t+r)) (z+1) true) ∧
  Switch x (t+d) (z+1) true ∧ Switch x (t+d+2) (z+1) false

variable {x y : Row} {z : Int} {p c : Bool} {t : Nat}

theorem states (h : Packet y z p c) (t : Nat) (r : t≤5) :
    let w := prediction (bits p c (y (z+7)) (y (z+8))) t
    broken (face (Rule30.run y t) z)=broken w ∧ report (face (Rule30.run y t) z)=report w := by
  have eq (i : Nat) (l : i≤3) :
      face (Rule30.run y t) z i=prediction (bits p c (y (z+7)) (y (z+8))) t i :=
    sound h t i (by omega)
  dsimp only [broken,report]
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact ⟨rfl,rfl⟩

theorem detect (h : Calm y z) (e : z%2=1) :
    report (face y z)=true ↔ Junction y (z+1) true := by
  simp only [report,face,Bool.and_eq_true,Bool.not_eq_true',Int.natCast_zero,
    Int.add_zero,Int.natCast_one]
  constructor
  · rintro ⟨⟨⟨b,d⟩,f⟩,w⟩
    refine ⟨?_,d,?_,?_⟩
    · intro i l
      by_cases g : i<z
      · exact h _ g
      rw [show i=z by omega,b,e];rfl
    · rw [show z+1+1=z+↑(2:Nat) by omega];exact f
    rw [show z+1+2=z+↑(3:Nat) by omega];exact w
  rintro ⟨u,b,d,f⟩
  rw [u _ (by omega),e,show z+↑(2:Nat)=z+1+1 by omega,
    show z+↑(3:Nat)=z+1+2 by omega,b,d,f]
  decide

theorem firing (h : Packet (Rule30.run x t) z p c) : Fire x t z (waitTicks p c) := by
  have bound : waitTicks p c≤5 := by cases p <;> cases c <;> decide
  let y := Rule30.run x t
  obtain ⟨a,v⟩ := times (calendar p c (y (z+7)) (y (z+8)))
  refine ⟨?_,?_⟩
  · intro r l
    have h' := states h r (by omega)
    have f := beyond h.1 r
    have u := v r l
    rw [Rule30.run_add]
    refine ⟨⟨h.1.1,f,?_⟩,?_⟩
    · rintro ⟨s,k⟩
      have g := h'.1.trans u.1
      simp [broken,face,s,k] at g
    intro g
    have z' := (detect f h.1.1).mpr g
    have b := h'.2.trans u.2
    rw [z'] at b
    contradiction
  have g := (detect (beyond h.1 _) h.1.1).mp ((states h _ bound).2.trans a)
  rw [←Rule30.run_add] at g
  have e := h.1.1
  exact Recovery.double g (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head

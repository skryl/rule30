import Rule30.DoubleTapeQuadWatchEdge
import Rule30.DoubleTapeQuadPeriod

/-!
Any ultimately periodic list of marked tables works indefinitely.
The same finite encoding serves all four initial states. In a
four-cycle one cell selects between two perpetual report phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
set_option Elab.async false

def code (p : Program) (n r : Nat) (s : List Bool → State) :=
  Stream.compile (list (load p)) (3*n) (3*r) s

theorem repeats (p : Program) (n r : Nat) (hr : 0<r) (h : ∀ j≥n, p (j+r)=p j) :
    Stream.Repeats (list (load p)) (3*n) (3*r) := by
  refine ⟨by omega,?_⟩
  intro i lo
  simp only [list,load,show (i+3*r)/3=i/3+r by omega,show (i+3*r)%3=i%3 by omega,
    h _ (by omega : n≤i/3)]

theorem encoded (p : Program) (n r : Nat) (hr : 0<r) (h : ∀ j≥n, p (j+r)=p j)
    (s : List Bool → State) (w : List Bool) : (code p n r s).row w=input p (s w) :=
  (repeats p n r hr h).built s w

theorem periodic (p : Program) (n r : Nat) (hr : 0<r) (h : ∀ j≥n, p (j+r)=p j)
    (s : List Bool → State) (w : List Bool) (t : Nat) :
    detector.fires (run ((code p n r s).row w) t) ↔
      ∃ i,t=9990*i+3330 ∧ (p i).enabled=true ∧ current p (s w) i=(p i).target := by
  rw [encoded p n r hr h]
  exact report _ _ _

def wheel : Program := fun _ => ⟨true,0,fun q => q+1⟩
def initial (w : List Bool) : State := if w.headD false then 3 else 0
def machine := code wheel 0 1 initial

theorem loaded (w : List Bool) : machine.row w=input wheel (initial w) :=
  encoded wheel 0 1 (by decide) (fun _ _ => rfl) _ _

theorem single (j : Int) : machine.row [false] j≠machine.row [true] j ↔ j= -2 := by
  rw [loaded,loaded]
  exact Stream.single _ _

theorem wheel_state (s : State) (n : Nat) :
    (current wheel s n).val=(s.val+n)%4 := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt s.isLt).symm
  | succ n ih =>
    rw [current]
    change ((current wheel s n).val+1)%4=(s.val+(n+1))%4
    rw [ih];omega

theorem perpetual (b : Bool) (t : Nat) :
    detector.fires (run (machine.row [b]) t) ↔
      ∃ i,t=39960*i+3330+9990*b.toNat := by
  rw [loaded,report]
  constructor
  · rintro ⟨i,rfl,_,a⟩
    have l := wheel_state (initial [b]) i
    rw [a] at l
    refine ⟨i/4,?_⟩
    cases b <;> simp [wheel,initial] at l ⊢ <;> omega
  rintro ⟨i,rfl⟩
  refine ⟨4*i+b.toNat,by omega,rfl,Fin.ext ?_⟩
  rw [wheel_state]
  cases b <;> simp [initial,wheel] <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch

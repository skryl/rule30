import Rule30.PentaPitchWireCoil

/-! An instantaneous local alarm on two existing cells of the
auxiliary line. The final five preload positions must be blank. -/
namespace Rule30.Penta.Pitch.Wire.Train.Coil
set_option Elab.async false

def Safe (N : Nat) (a : Bits) := ∀j,j<N → N≤j+5 → a j=false

def high (D N : Nat) (s : State) := s.back (lower D N) && s.back (top D N)
def alarm (D N : Nat) (a mask : Bits) (x : Film) : Bits :=
  fun t => high D N (loaded D N a mask x t)

variable {D N : Nat} {a : Bits} (mask : Bits) (x : Film)

theorem straight (D N : Nat) (a : Bits) (u v : Nat) (n : Int)
    (b : n+↑v≤top D N) :
    (loaded D N a mask x (u+v)).back n=(loaded D N a mask x u).back (n+↑v) := by
  induction v generalizing n with
  | zero => simp
  | succ v ih =>
    rw [←Nat.add_assoc,loaded]
    have e : n+1<↑(delay D N) := by unfold top at b;omega
    simp only [step,if_pos e]
    rw [ih _ (by omega),show n+1+↑v=n+↑(v+1) by omega]

theorem coincidence (D N : Nat) (a : Bits) (u : Nat) :
    alarm D N a mask x (u+105*D)=
      (watch D N a mask x u && watch D N a mask x (u+105*D)) := by
  have f : lower D N+↑(105*D:Nat)=top D N := by unfold lower gap;omega
  rw [alarm,high,straight mask x _ _ _ _ _ _ (by omega),f]
  rfl

variable (d : 3≤D) (b : Safe N a)
include d b

theorem before {t : Nat} (e : t<105*D) :
    (loaded D N a mask x t).back (lower D N)=false := by
  have f : lower D N+↑t≤top D N := by unfold lower gap;omega
  have g := straight mask x _ _ a 0 t _ f
  rw [Nat.zero_add,loaded,installed] at g
  simp only at g
  rw [g]
  cases u : preload D N a (lower D N+↑t)
  · rfl
  obtain ⟨j,l,y,p⟩ := (initialized d _ _ _).mp u
  have r : N≤j+5 := by
    by_cases h : j+5<N
    · have q := Nat.mul_le_mul_left D (show j+6≤N by omega)
      rw [Nat.mul_add] at q
      unfold lower top gap delay at p;omega
    omega
  rw [b j l r] at y;contradiction

theorem time (t : Nat) :
    alarm D N a mask x t=true ↔
      ∃u,t=u+105*D ∧ watch D N a mask x u=true ∧ watch D N a mask x (u+105*D)=true := by
  constructor
  · intro r
    by_cases e : t<105*D
    · rw [alarm,high,before mask x d b e] at r;contradiction
    obtain ⟨u,f⟩ : ∃u,t=u+105*D := ⟨t-105*D,by omega⟩
    rw [f,coincidence,Bool.and_eq_true] at r
    exact ⟨u,f,r⟩
  rintro ⟨u,rfl,y,z⟩
  rw [coincidence,y,z];rfl

theorem exact :
    (∃t,alarm D N a mask x t=true) ↔
    ∃u,watch D N a mask x u=true ∧ watch D N a mask x (u+105*D)=true := by
  constructor
  · rintro ⟨t,y⟩
    obtain ⟨u,_,p⟩ := (time mask x d b t).mp y
    exact ⟨u,p⟩
  rintro ⟨u,p⟩
  exact ⟨_,(time mask x d b _).mpr ⟨u,rfl,p⟩⟩

end Rule30.Penta.Pitch.Wire.Train.Coil

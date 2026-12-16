import Rule30.TrackHeartbeatPulse

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Even deleting events or permitting bounded jitter does not
let a raw level encode a sufficiently sparse clock. -/

def charge (i z : Int) := 3*(i+2-z).toNat+1

variable {x : Row} {z i : Int} {s : Nat} {f : Nat → Nat}

theorem returnBy (d : Center.Edge x z) (l : z<i+↑s) (b : Bool) :
    ∃t,s≤t ∧ t≤4*s+charge i z ∧ run x t i=b := by
  cases b
  · obtain ⟨t,a,h,e⟩ := dark d l
    exact ⟨t,a,by unfold stretch at h;unfold charge;omega,e⟩
  obtain ⟨t,a,h,e⟩ := bright d (i:=i) (s:=s) (by omega)
  exact ⟨t,a,by unfold stretch at h;unfold charge;omega,e⟩

def Slack (x : Row) (i : Int) (b : Bool) (f : Nat → Nat) (W T : Nat) :=
  ∀t,T≤t → run x t i=b → ∃j,f j≤t+W ∧ t≤f j+W

def Ordered (f : Nat → Nat) := ∀j k,j≤k → f j≤f k

theorem rate {W T : Nat} {b : Bool} (d : Center.Edge x z) (m : Ordered f)
    (a : Slack x i b f W T) : ∃K,∀j,f j≤4^j*K := by
  let S := T+(z-i+1).toNat
  let B := 5*S+charge i z+2*W+1
  let next := fun j => f j+W+S+1
  have once (u : Nat) (l : S≤u) : ∃k,f k≤4*u+charge i z+W ∧ u≤f k+W := by
    obtain ⟨t,g,h,e⟩ := returnBy d (i:=i) (s:=u) (by unfold S at l;omega) b
    obtain ⟨k,r,v⟩ := a t (by unfold S at l;omega) e
    exact ⟨k,by omega,by omega⟩
  have estimate (j : Nat) : next j+B≤4^j*(2*B) := by
    induction j with
    | zero =>
      obtain ⟨k,r,_⟩ := once S (Nat.le_refl _)
      have := m 0 k (Nat.zero_le _)
      rw [Nat.pow_zero,Nat.one_mul]
      unfold next B
      omega
    | succ j ih =>
      obtain ⟨k,r,v⟩ := once (next j) (by unfold next;omega)
      have lt : j<k := by
        by_cases q : k≤j
        · have := m k j q
          unfold next at v
          omega
        omega
      have := m (j+1) k lt
      rw [Nat.pow_succ,Nat.mul_comm (4^j) 4,Nat.mul_assoc]
      unfold next B at *
      omega
  exact ⟨2*B,fun j => by have := estimate j;unfold next at this;omega⟩

end Rule30.TrackHeartbeat

import Rule30.PentaPitchWireTrain

/-! Every possible occupied index has the correct timing to
release at the next passing marker. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

def gate (D t j : Nat) := paint (21*D) t 0 (pin j)
def waiting (D N : Nat) (mask : Bits) (x : Film) (t j : Nat) :=
  ∃r : Nat,r≤stride D-18 ∧ wire D N mask x t (index D N j+↑r)=true

theorem beats (D t j : Nat) :
    gate D t j=true ↔ ∃q : Int,↑t=↑(send j)+↑(21*D)*q := by
  rw [gate,paint,lit]
  constructor
  · rintro ⟨k,q,a,b⟩
    have f : k=↑j := by unfold pin at a;omega
    subst k;exact ⟨q,by unfold send;omega⟩
  rintro ⟨q,b⟩
  exact ⟨j,q,by unfold pin;omega,by unfold send at b;omega⟩

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (mask : Bits) (x : Film)
include d h

theorem timed {t j r : Nat} (v : wire D N mask x t (index D N j+↑r)=true) :
    ∃q : Int,↑t+↑r=↑(send j)+↑(21*D)*q := by
  obtain ⟨k,_,_,f⟩ := (transported d h mask x _ _).mp v
  have s := (duration d h j).1
  refine ⟨↑k-↑j,?_⟩
  simp only [target,Nat.mul_add,Int.natCast_add,Int.natCast_mul] at f s ⊢
  rw [Int.mul_sub,Int.mul_assoc,Int.mul_assoc]
  omega

theorem ready {t j r : Nat} (l : r<stride D)
    (v : wire D N mask x t (index D N j+↑r)=true) : gate D t j=true ↔ r=0 := by
  obtain ⟨q,f⟩ := timed d h mask x v
  rw [beats]
  constructor
  · rintro ⟨p,g⟩
    by_cases u : p<q
    · have b := Int.mul_le_mul_of_nonneg_left (show p+1≤q by omega)
        (show 0≤(↑(21*D):Int) by omega)
      rw [Int.mul_add,Int.mul_one] at b
      unfold stride at l;omega
    have b := Int.mul_le_mul_of_nonneg_left (show q≤p by omega)
      (show 0≤(↑(21*D):Int) by omega)
    omega
  rintro rfl;exact ⟨q,by omega⟩

theorem release (t j : Nat) :
    wire D N mask x t (index D N j)=true ↔ waiting D N mask x t j ∧ gate D t j=true := by
  constructor
  · intro a
    have v : wire D N mask x t (index D N j+↑(0:Nat))=true := by simpa
    exact ⟨⟨0,Nat.zero_le _,v⟩,(ready d h mask x (by have := size d;omega) v).mpr rfl⟩
  rintro ⟨⟨r,p,v⟩,w⟩
  have e := (ready d h mask x (by have := size d;omega) v).mp w
  simpa [e] using v

end Rule30.Penta.Pitch.Wire.Train

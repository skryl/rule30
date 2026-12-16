import Rule30.PentaPitchWireBeat

/-! Each anchor has a single holding bit. Between anchors there
are exactly seventeen one-step cells, independent of D and N. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

def flight (D N j i : Nat) := index D N (j+1)-↑(i+1)
def crossing (j i : Nat) := pin (j+1)+↑(i+1)

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (mask : Bits) (x : Film)

theorem dist (j i : Nat) : crossing j i+1=crossing j (i+1) := by
  unfold crossing;omega

theorem endOf (j : Nat) : crossing j 16+1=pin j := by
  unfold crossing pin;omega

theorem evolve (D N j : Nat) : index D N (j+1)=index D N j+↑(stride D) := by
  unfold index
  rw [Nat.mul_succ];omega

include d

omit d in
theorem order {j k : Nat} (N : Nat) (v : j<k) :
    index D N j+↑(stride D)≤index D N k := by
  have a := Nat.mul_le_mul_left (stride D) (show j+1≤k by omega)
  rw [Nat.mul_succ] at a
  unfold index;omega

theorem mid {n : Int} {j : Nat} (b : index D N j<n) (g : n<index D N (j+1))
    (t : Nat) : wire D N mask x (t+1) (n-1)=wire D N mask x t n := by
  rw [wire,relay,show n-1+1=n by omega]
  cases e : inject D N mask (here t) (x t) n
  · simp
  obtain ⟨k,_,_,f⟩ := (sends d _ _ _ _ _).mp e
  by_cases c : k<j
  · have := order (D:=D) N c;omega
  by_cases c : j+1<k
  · have := order (D:=D) N c;omega
  have : k=j ∨ k=j+1 := by omega
  rcases this with rfl|rfl <;> omega

theorem stay (N t j r : Nat) (b : r+1<stride D) :
    wire D N mask x (t+1) (index D N j+↑r)=
    wire D N mask x t (index D N j+↑(r+1)) := by
  rw [show index D N j+↑r=index D N j+↑(r+1)-1 by omega]
  exact mid d mask x (j:=j) (by omega) (by rw [evolve];omega) t

theorem shift (N t j i : Nat) (b : i<16) :
    wire D N mask x (t+1) (flight D N j (i+1))=
    wire D N mask x t (flight D N j i) := by
  rw [show flight D N j (i+1)=flight D N j i-1 by unfold flight;omega]
  exact mid d mask x (j:=j) (by unfold flight;rw [evolve];have := size d;omega)
    (by unfold flight;omega) t

include h

theorem held (t j : Nat) :
    waiting D N mask x (t+1) j ↔
      (waiting D N mask x t j ∧ gate D t j≠true) ∨ wire D N mask x t (flight D N j 16)=true := by
  have g := size d
  have last : flight D N j 16=index D N j+↑(stride D-18+1) := by
    rw [flight,evolve];omega
  constructor
  · rintro ⟨r,b,u⟩
    rw [stay d mask x _ _ _ _ (by omega)] at u
    by_cases e : r=stride D-18
    · right;rw [last,←e];exact u
    exact Or.inl ⟨⟨r+1,by omega,u⟩,fun y => by
      have := (ready d h mask x (by omega) u).mp y;omega⟩
  rintro (⟨⟨r,b,u⟩,v⟩|u)
  · have l : r≠0 := mt (ready d h mask x (by omega) u).mpr v
    refine ⟨r-1,by omega,?_⟩
    rw [stay d mask x _ _ _ _ (by omega),show r-1+1=r by omega]
    exact u
  refine ⟨stride D-18,Nat.le_refl _,?_⟩
  rw [stay d mask x _ _ _ _ (by omega),←last];exact u

end Rule30.Penta.Pitch.Wire.Train

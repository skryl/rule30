import Rule30.PentaMirrorTape

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

/-- This scalar path will be realized by a single moving mark. -/
def wall (D N : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let x := wall D N t
    if tape D N (t+x)=.go then x+1 else x

def loc (D N t : Nat) := t+wall D N t

theorem holds (a : ∀i,i<n → tape D N (loc D N t+i)≠.go) :
    wall D N (t+n)=wall D N t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := ih (fun i l => a i (by omega))
    rw [←Nat.add_assoc,wall]
    rw [b,show t+n+wall D N t=loc D N t+n by unfold loc;omega,
        if_neg (a n (by omega))]

theorem rides (a : ∀i,i<n → tape D N (loc D N t+2*i)=.go) :
    wall D N (t+n)=wall D N t+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := ih (fun i l => a i (by omega))
    rw [←Nat.add_assoc,wall]
    rw [b,show t+n+(wall D N t+n)=loc D N t+2*n by unfold loc;omega,
      if_pos (a n (by omega)),Nat.add_assoc]


theorem grows {a b : Nat} (D N : Nat) (e : a≤b) : wall D N a≤wall D N b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero e];exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h];exact Nat.le_refl _
    have := ih (by omega)
    conv => rhs;rw [wall]
    split <;> omega

theorem injective {a b : Nat} (e : loc D N a=loc D N b) : a=b := by
  unfold loc at e
  rcases Nat.le_total a b with l|l <;> have := grows D N l <;> omega

theorem first (g : Good D N) : wall D N (date D N 0)=place D N 0 := by
  have a : wall D N (0+8)=wall D N 0 := by
    apply holds
    intro i l
    rw [loc,wall,Nat.zero_add,tape,if_pos l]
    decide
  rw [Nat.zero_add,wall] at a
  obtain ⟨f,e,_⟩ := coords g 0
  rw [show early 0=8 by rfl] at e
  rw [show date D N 0=8+place D N 0 by omega]
  have b : ∀i,i<place D N 0 → tape D N (loc D N 8+2*i)=.go := by
    intro i l
    rw [loc,a,tape,if_neg (by omega),if_pos (by omega)]
  rw [rides b,a,Nat.zero_add]


end Rule30.Penta.Mirror

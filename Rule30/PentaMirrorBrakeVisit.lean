import Rule30.PentaMirrorBrakePosts

/-! A stop is visited once. The first tick makes the copy and the
last tick lets the mark leave. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


variable {D N k n t : Nat}

theorem bound (D N u t : Nat) : wall D N t≤wall D N u+(t-u) := by
  by_cases e : t≤u
  · exact Nat.le_trans (grows D N e) (Nat.le_add_right _ _)
  obtain ⟨w,rfl⟩ : ∃w,t=u+w := ⟨t-u,by omega⟩
  clear e
  rw [Nat.add_sub_cancel_left]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [←Nat.add_assoc,wall]
    split <;> omega

theorem earlyWait (D N t : Nat) (l : t≤8) : wall D N t=0 := by
  have h : wall D N (0+t)=wall D N 0 := by
    apply holds
    intro j a
    rw [loc,wall,Nat.zero_add,tape,if_pos (by omega)]
    decide
  rwa [Nat.zero_add,wall] at h

variable (g : Good D N)
include g

theorem visiting (k : Nat) (l : n≤length k) :
    wall D N (date D N k+n)=place D N k := by
  refine (holds ?_).trans (meets g k)
  intro i a
  have b := large g
  rw [loc,meets g,(coords g k).1,Mirror.read g _ (by unfold length at l;omega),
     block,if_pos (by omega : i<length k)]
  split
  · unfold flash;split <;> decide
  decide

theorem arrival (k : Nat) (h : wall D N t=place D N k) : date D N k≤t := by
  cases k with
  | zero =>
    have b := bound D N 8 t
    rw [earlyWait D N 8 (by omega),h] at b
    obtain ⟨_,a,p⟩ := coords g 0
    rw [show early 0=8 by rfl] at a
    omega
  | succ k =>
    have b := bound D N (date D N k+length k) t
    rw [visiting g _ (Nat.le_refl _),h] at b
    have a := farther g k
    have e := speed g k
    dsimp only at e
    omega

theorem departure (k : Nat) (h : wall D N t=place D N k) :
    t≤date D N k+length k := by
  have a : wall D N (date D N k+length k+1)=place D N k+1 := by
    have b := large g
    rw [wall,visiting g _ (Nat.le_refl _),
      show date D N k+length k+place D N k=due D N k+length k by
        have := (coords g k).1;omega,
      Mirror.read g _ (by unfold length;omega),block,if_neg (by unfold length;omega : length k≠0),
      if_neg (by omega : ¬length k<length k),if_pos rfl]
  by_cases l : t≤date D N k+length k
  · exact l
  have y := grows D N (show date D N k+length k+1≤t by omega)
  rw [a,h] at y
  omega

theorem atPanel (k : Nat) (h : wall D N t=place D N k) :
    color D N (run seed t) (place D N k)=tape D N (t+place D N k) := by
  have a := arrival g k h
  have b := departure g k h
  obtain ⟨r,rfl⟩ : ∃r,t=date D N k+r := ⟨t-date D N k,by omega⟩
  have v : r≤length k := by omega
  have u : 0<length k := by unfold length;omega
  have l : length k<78474 := by unfold length;omega
  have z := large g
  rw [color,panel g,timing _ _ _ _ _ u l v,
    show date D N k+r+place D N k=due D N k+r by have := (coords g k).1;omega,
    Mirror.read g _ (by omega),block]
  split
  · rfl
  split <;> split <;> first | rfl | omega

end Rule30.Penta.Mirror.Brake

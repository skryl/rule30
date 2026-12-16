import Rule30.PentaMirrorBrakeVisit

/-! Only the color at the current mark is ever used. At each visited
site the fixed panel and the raw oscillator give the original color. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


variable {D N k n t : Nat} (g : Good D N)
include g

theorem origin (h : wall D N t=0) :
    color D N (run seed t) 0=tape D N (t+0) := by
  have v := starts g
  have y : wall D N 9=1 := by
    rw [wall,earlyWait _ _ 8 (by decide),tape,if_pos (by omega : 8+0<due D N 0)]
    rfl
  have a : t≤8 := by
    by_cases s : t≤8
    · exact s
    have b := grows D N (show 9≤t by omega)
    omega
  rw [color,field,if_pos rfl,←Nat.zero_add t,timing _ _ _ _ _ (by decide) (by decide) a,
    tape,if_pos (by omega : 0+t+0<due D N 0)]
  repeat' first | rfl | split | omega

theorem between (s : wall D N t≠0) (e : ∀k,wall D N t≠place D N k) :
    tape D N (t+wall D N t)=.go := by
  by_cases a : t+wall D N t<due D N 0
  · rw [tape,if_pos a,if_neg]
    intro h
    exact s (earlyWait _ _ _ (by omega))
  obtain ⟨k,r,y,b⟩ := decomposition g _ (Nat.le_of_not_lt a)
  rw [y,Mirror.read g _ b,block]
  have h : length k≤r := by
    by_cases d : length k≤r
    · exact d
    have l := visiting g k (show r≤length k by omega)
    have z : t=date D N k+r := by
      apply injective (D:=D) (N:=N)
      rw [loc,loc,l]
      have := (coords g k).1
      omega
    exact (e k (z ▸ l)).elim
  have u : 0<length k := by unfold length;omega
  rw [if_neg (by omega),if_neg (by omega)]

theorem agrees (t : Nat) :
    color D N (run seed t) (wall D N t)=tape D N (t+wall D N t) := by
  by_cases h : wall D N t=0
  · rw [h];exact origin g h
  by_cases u : ∃k,wall D N t=place D N k
  · obtain ⟨k,y⟩ := u
    rw [y]
    exact atPanel g k y
  have e : ∀k,wall D N t≠place D N k := fun k y => u ⟨k,y⟩
  rw [between g h e,color,field,if_neg h,if_neg (e _),gate]

end Rule30.Penta.Mirror.Brake

import Rule30.QuickStopFreeWaveRoute

/-! The cover may be started at any ordinary missed trial.
Its two or three transitions are taken out of the true orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Wave

variable {x : Row} {t k j i tag : Nat}

theorem start (a : Primed x) (h : delay x=0) : (layer 0).has x := by
  obtain ⟨z,u,l⟩ := Upper.witness x 33
  obtain ⟨r,_,g⟩ := profile a
  have v : z%2^30=key r%2^30 := residue (fun j b => u j (by omega)) g.2
  unfold key at v
  let y := z/2^20
  have q : y<8192 := by unfold y;omega
  have e : key y=z := by unfold key y;omega
  have w := beginAt ⟨y/64,by omega⟩ ⟨y%64,by omega⟩
  dsimp only at w
  rw [show 64*(y/64)+y%64=y by omega,Begin,e] at w
  rw [tap u (by decide)] at h
  obtain ⟨b,c,f⟩ := w h
  exact ⟨⟨_,b⟩,trim u c f⟩

theorem walk (a : Primed x) (p : ∀ j<k,issued x j=false)
    (m : 0<k) (b : k≤3) (l : t≤11*k) : (layer t).has (run x t) := by
  induction t with
  | zero =>
    have h := p 0 m
    simp [issued,choice,run] at h
    exact start a h
  | succ t ih =>
    obtain ⟨i,u⟩ := ih (by omega)
    obtain ⟨w,r,v⟩ := route ⟨t,by omega⟩ i
    dsimp only at w
    have y (e : t%11=0) : choose (sample ((layer t).get i.val))=0 := by
      have q := p (t/11) (by omega)
      simp only [issued,choice,decide_eq_false_iff_not,
        show 11*(t/11)=t by omega] at q
      rw [←tap u (by omega)]
      exact Classical.byContradiction q
    obtain ⟨c,e⟩ := extend u r
    obtain ⟨f,d,g⟩ := v (show t<33 by omega) y c
    have z := e.step
    rw [drive a p _ (by omega)] at z
    exact ⟨⟨_,f⟩,trim z d g⟩

theorem reached (a : Primed x) (p : ∀ d<k,issued x d=false)
    (m : 0<j) (b : j≤3) (h : j≤k) :
    (layer (11*j)).has (run x (11*k)) := by
  let v := k-j
  have u : Primed (run x (11*v)) :=
    a.visit (fun d l => p _ (by unfold v at l;omega))
  have q (d : Nat) (l : d<j) : issued (run x (11*v)) d=false := by
    have g := p (v+d) (by unfold v;omega)
    rwa [issued,choice,Nat.mul_add,run_add] at g
  have y := walk u q m b (Nat.le_refl _)
  rw [←run_add,show 11*v+11*j=11*k by unfold v;omega] at y
  exact y

theorem original {y : Row} (h : Source t i tag)
    (u : Upper y ((layer t).width i) ((layer t).get i)) (r : tag=39 ∨ tag=125) :
    (path tag 0).has y := by
  obtain ⟨m,w,e⟩ := h
  refine ⟨⟨_,m⟩,?_⟩
  dsimp only
  rw [w,e,if_pos r]
  exact u

theorem revised {y : Row} (h : Source t i tag)
    (u : Upper y ((layer t).width i) ((layer t).get i)) (r : ¬(tag=39 ∨ tag=125)) :
    (path tag 0).has (Ten.change y) := by
  obtain ⟨m,w,e⟩ := h
  refine ⟨⟨_,m⟩,?_⟩
  dsimp only
  rw [w,e,if_neg r]
  intro j l
  rw [Ten.change,u j l,Nat.testBit_xor,show 512=2^9 by decide,Nat.testBit_two_pow]
  by_cases b : j=9
  · subst j
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

end Rule30.Quick.Stop.Free.Port.Map.Wave

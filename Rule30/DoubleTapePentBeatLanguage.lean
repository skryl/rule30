import Rule30.DoubleTapePentBeatReference

/-! Language of length-eleven windows. All but two words have
simultaneous negative witnesses in the same five-literal control. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
set_option Elab.async false
set_option maxRecDepth 8192

private def matchAt : Nat → Bool × Nat
  | 0 => (false,555)
  | 1 => (true,651)
  | 2 => (true,652)
  | 3 => (true,653)
  | 4 => (true,652)
  | 5 => (false,5678)
  | 6 => (false,5679)
  | 7 => (false,5680)
  | 8 => (true,735)
  | 9 => (true,634)
  | _ => (false,274)

private theorem near (b next : Bool) (j : Fin 11) (u : j.val≠7) (v : j.val≠8) :
    let (e,t) := matchAt j.val
    t<period e ∧ ∀ i : Fin 11,clock true b 0 next (1243+j.val+i.val)=
      clock e false 1 true (t+i.val) := by decide +revert +kernel

private theorem short (r : Bool) :
    let (e,t) := matchAt (7+r.toNat)
    t<period e ∧ ∀ i : Fin 10,(word r).testBit i.val=
      clock e false 1 true (t+i.val) := by decide +revert +kernel

variable {x y : Row} {e b next : Bool} {q : State} {t : Nat}

theorem Control.slot (a : Control x) (l : t<period e)
    (h : ∀ r,¬reads r (clock e b q next) t) :
    found x (samples (clock e b q next) t 11) := by
  by_cases g : e=true ∧ q=0 ∧ 1243≤t ∧ t≤1253
  · obtain ⟨rfl,rfl,m,w⟩ := g
    have z := fun r => mt (detect true b 0 next r l).mpr (h r)
    have u : t≠1250 := fun f => z false ⟨rfl,rfl,f⟩
    have v : t≠1251 := fun f => z true ⟨rfl,rfl,f⟩
    let j : Fin 11 := ⟨t-1243,by omega⟩
    have d : 1243+j.val=t := by dsimp [j];omega
    have f := near b next j (by omega) (by omega)
    cases c : matchAt j.val with
    | mk r k =>
      rw [c] at f
      change k<period r ∧ ∀ i : Fin 11,clock true b 0 next (1243+j.val+i.val)=
          clock r false 1 true (k+i.val) at f
      rw [d] at f
      rw [show samples (clock true b 0 next) t 11=samples (clock r false 1 true) k 11
        from funext f.2]
      exact a.has _ _ f.1
  have z := times e
  by_cases w : next=false ∧ period e≤t+543
  · obtain ⟨rfl,k⟩ := w
    rw [show samples (clock e b q false) t 11=samples (plain e) (t-delay e) 11 from ?_]
    · exact a.stock _ _
    funext i
    rw [samples,samples,clock,if_neg (by simp),strip,if_neg (by omega),if_neg (by simp),
      quiet _ _ _ (by omega),show t+i.val-delay e=t-delay e+i.val by omega]
  rw [show samples (clock e b q next) t 11=samples (clock e b 1 true) t 11 from ?_]
  · exact a.has _ _ l
  funext i
  have plainBit : pulse e q (t+i.val-delay e)=pulse e 1 (t+i.val-delay e) := by
    by_cases f : e=true ∧ q=0 ∧ t+i.val-delay e=135
    · obtain ⟨rfl,rfl,u⟩ := f
      rw [show delay true=1118 from rfl] at u
      exact False.elim (g ⟨rfl,rfl,by omega,by omega⟩)
    rw [pulse,if_neg f,pulse,if_neg (fun c => absurd c.2.1 (by decide))]
  cases next
  · have lt : t+543<period e := by exact Nat.lt_of_not_le (fun h => w ⟨rfl,h⟩)
    simp [samples,clock,strip,plainBit,show ¬period e≤t+i.val by omega,
      show ¬period e≤t+i.val+533 by omega]
  simp only [samples,clock,strip,plainBit]

theorem found.shorter {k m : Nat} {b : Nat → Bool}
    (a : found x (samples b t m)) (l : k≤m) : found x (samples b t k) := by
  obtain ⟨i,bound,u⟩ := a
  exact ⟨i,bound,funext fun j => congrFun u ⟨j.val,by omega⟩⟩

theorem Control.short (a : Control x) {r : Bool} {b : Nat → Bool}
    (h : reads r b t) : found x (samples b t 10) := by
  have f := Beat.short r
  cases c : matchAt (7+r.toNat) with
  | mk e i =>
    rw [c] at f
    change i<period e ∧ ∀ j : Fin 10,(word r).testBit j.val=
      clock e false 1 true (i+j.val) at f
    rw [show samples b t 10=samples (clock e false 1 true) i 10 from ?_]
    · exact (a.has e false f.1).shorter (by decide)
    exact funext fun j => (h ⟨j.val,by omega⟩).trans (f.2 j)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat

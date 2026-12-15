import Rule30.QuickStopCadenceMemoryStream

/-! The inward flight is protected even if arbitrary instructions continue after the terminal choice. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

variable {p : Program} {x : Row} {b : Bool} {n j t : Nat}

private theorem rewind (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

private theorem same {u v : Row} {s : Box} (h : Ready (rail t) s (move u))
    (eq : ∀ i : Int,i≤20 → v i=u i) (l : s.width≤21) :
    Ready (rail t) s (move v) := by
  refine ⟨fun i => (eq _ (by omega)).trans (h.1 i),?_⟩
  obtain ⟨i,a⟩ := h.2
  refine ⟨i,Eq.trans ?_ a⟩
  apply Twenty.equal_mod
  intro d e
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,eq _ (by omega)]

private theorem advance {r s : Box} {route : Nat}
    (h : Ready (rail t) r (move (history p x (j+t))))
    (e : Pass (field t 1) r s route) (l : s.width≤21) :
    Ready (rail (t+1)) s (move (history p x (j+(t+1)))) := by
  rw [←rewind] at h
  have v := h.tick e (by omega)
  rw [show step (move (history p x (j+t)))=move (step (history p x (j+t))) by
    funext i
    simp only [move,step,show i-1+1=i+1-1 by omega]] at v
  rw [←Nat.add_assoc]
  exact same v (stepAt _ _ _) l

theorem through (a : Primed (frame p x n)) (d : delay (frame p x n)=2)
    (l : t≤22) : Ready (rail t) (Port.stage 2 t) (move (history p x (11*n+t))) := by
  by_cases k : t<11
  · rw [observe _ _ _ k,←d]
    exact a.stages (by rw [d];change t≤22;omega)
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t=10
    · subst t
      have h := a.stages (t:=11) (by rw [d];decide)
      rw [d] at h
      apply same h _ (by decide)
      intro i u
      rw [←Nat.add_assoc,stepAt _ _ _ _ u,observe _ _ _ (by decide)]
      rfl
    have h := ih (by omega) (by omega)
    have f := route 2 (by decide) ⟨t,l⟩
    exact advance h f.1
      ((show ∀ i : Fin 22,11≤i.val → (Port.stage 2 (i.val+1)).width≤21 by decide +kernel)
        ⟨t,l⟩ (by dsimp;omega))

theorem fire (a : Primed (frame p x n)) (d : delay (frame p x n)=2) :
    Armed (frame p x (n+2)) ∧ hit (frame p x (n+2))=true := by
  have h := through a d (t:=22) (by decide)
  rw [show 11*n+22=11*(n+2) by omega,start] at h
  obtain ⟨j,v⟩ := h.2
  have m : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [m] at v
  change low (move (frame p x (n+2)))%4096=2333 at v
  have w := low_split (frame p x (n+2))
  have west : frame p x (n+2) 0=true := by
    cases r : frame p x (n+2) 0 <;> rw [r] at w <;> simp at w <;> first | rfl | omega
  rw [west] at w
  simp at w
  refine ⟨⟨?_,by omega⟩,?_⟩
  · intro i
    cases i with
    | zero => exact west
    | succ i =>
      have r := h.1 i
      rw [move,show -(i:Int)-1= -↑(i+1:Nat) by omega] at r
      exact r
  rw [hit,word,Nat.shiftRight_eq_div_pow,
    show low (move (frame p x (n+2)))/2^7%32=18 by omega]
  decide

theorem pulse (a : Armed (frame p x n)) (d : hit (frame p x n)=true)
    (l : t≤33) : Ready (rail t) (Free.layer true t) (move (history p x (11*n+t))) := by
  induction t with
  | zero =>
    rw [Nat.add_zero,start,←d]
    exact round a (by rw [d];decide)
  | succ t ih =>
    exact advance (ih (by omega)) (Free.checked true ⟨t,l⟩).1
      ((show ∀ i : Fin 33,(Free.layer true (i.val+1)).width≤21 by decide +kernel) ⟨t,l⟩)

end Rule30.Quick.Stop.Free.Port.Cadence.Memory

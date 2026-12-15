import Rule30.CompassBellApertureSevenSoundPortStrideCursor

/-! Exact exhaustion and a two-command loop. A pulse is regenerated
at the last read station three ticks after the empty tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

variable {x : Row} {b : Int} {m n i t : Nat} {a : Bool}

theorem prior (m : Nat) (a : Bool) (i : Nat) (l : i<2*m) : ¬CTS.halted (source m a i) := by
  have r : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  rcases r with r|r
  · have h := (pairAt m 0 a (i/2) (by omega) (.inl (by omega))).2.1
    rw [←r,show m-i/2=m-i/2-1+1 by omega] at h
    rw [h,CTS.halted,whole,CTS.initial,first]
    exact List.cons_ne_nil _ _
  have h := (halfAt m 0 a (i/2) (by omega)).2.1
  rw [←r] at h
  rw [h,CTS.halted,half]
  cases m-(i/2+1) <;> simp [left]

theorem Inbound.deliver (h : Inbound x b false) : First x b 3 ∧ Pulse (run x 3) b := by
  obtain ⟨y,s,rfl⟩ := h
  have e := s.transfer
  rw [show b+41-41=b by omega] at e
  rw [←run_add,show age false+3=129 by decide]
  refine ⟨⟨?_,?_⟩,e.2⟩
  · rw [←run_add,show age false+3=129 by decide]
    exact e.2.now
  intro i l
  rw [←run_add]
  exact (e.1.1 _ (by simp [age];omega)).2

theorem exhaust (m n : Nat) :
    scan m n false (2*m)=⟨pairTime m,lane n⟩ ∧
    CTS.halted (source m false (2*m)) ∧
    empty (run (install m n false) (pairTime m)) (lane n)=true ∧
    First (install m n false) (lane n) (pairTime m+3) ∧
    Pulse (run (install m n false) (pairTime m+3)) (lane n) := by
  have e := pairAt m n false m (by omega) (.inr rfl)
  rw [Nat.sub_self,show entrance m n+lane m=lane n by unfold entrance;omega] at e
  have h := (setupPulse m n).arrival (2+13*m)
  rw [show lane (m+n)+82-41*↑(2+13*m:Nat)=lane n by unfold lane;omega,
    show 129*(2+13*m)=pairTime m+3 by unfold pairTime;omega] at h
  exact ⟨e.1,by rw [e.2.1];rfl,e.2.2.center.e,h⟩

theorem lap (h : Frame x b false 0 true) (i : Nat) : Frame (run x (13*i)) b false 0 true := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [show 13*(i+1)=13*i+11+2 by omega,run_add,run_add]
    exact ih.hold.write

theorem loop (m n : Nat) (h : 0<m) (i : Nat) :
    let j := 2*m-1+2*i
    let u := readTime m+13*i
    let y := install m n true
    scan m n true j=⟨u,lane n⟩ ∧ source m true j=half 0 true ∧
    Frame (run y u) (lane n) true 0 true ∧
    scan m n true (j+1)=⟨u+2,lane n⟩ ∧ source m true (j+1)=whole 0 true ∧
    Frame (run y (u+2)) (lane n) false 0 true := by
  have e : ∀i,
      scan m n true (2*m-1+2*i)=⟨readTime m+13*i,lane n⟩ ∧
      source m true (2*m-1+2*i)=half 0 true ∧
      Frame (run (install m n true) (readTime m+13*i)) (lane n) true 0 true := by
    intro i
    induction i with
    | zero => exact last m n true h
    | succ i ih =>
      obtain ⟨d,r,f⟩ := ih
      unfold scan at d
      unfold source at r
      have g := f.write
      rw [←run_add] at g
      rw [show 2*m-1+2*(i+1)=2*m-1+2*i+1+1 by omega,
        show readTime m+13*(i+1)=readTime m+13*i+2+11 by omega]
      refine ⟨by rw [scan,walk,walk,d,nextWrite f,nextRead g],
        by rw [source,sourceNext,sourceNext,r,append,recycle],?_⟩
      rw [run_add]
      exact g.hold
  obtain ⟨d,r,f⟩ := e i
  refine ⟨d,r,f,?_,?_,?_⟩
  · unfold scan at d
    rw [scan,walk,d,nextWrite f]
  · unfold source at r
    rw [source,sourceNext,r,append]
  rw [run_add]
  exact f.write

theorem noEmpty (m : Nat) (i : Nat) : ¬CTS.halted (source m true i) :=
  fun z=>Bool.false_ne_true ((decision m true).mp ⟨i,z⟩).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

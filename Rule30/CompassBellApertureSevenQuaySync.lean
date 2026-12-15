import Rule30.CompassBellApertureSevenQuayVisit

/-!
The layout at every visit is the exact live eastern word in the
corresponding physical row. Both copies use the same corrections
and the same single-digit diagnostic choices, if any.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (scanner Config Visit Fires play choose)
open Harbor (block readAt detector observed out due)
open Spring (Controls unedited)

variable {c : Track driver} {s : Row} {x : Nat} {v : Controls}

theorem Flight.all (g : Flight c s v) (a : Placed s x) (σ : Processor driver) :
    ∃ f : Nat → Config σ,
      f 0=initial σ c x ∧ (∀ n,Linked σ c (15*n) (block s v n) (f n)) ∧
      Nonempty (∀ n,Visit σ (observed s v n) (v n) (f n) (f (n+1))) := by
  let state (n : Nat) := {b // Linked σ c (15*n) (block s v n) b}
  let first : state 0 := ⟨initial σ c x,start a⟩
  have step (n : Nat) (b : state n) : ∃ y : state (n+1),
      Nonempty (Visit σ (observed s v n) (v n) b.val y.val) := by
    obtain ⟨b,⟨i,y,j,u,w,t⟩,l⟩ := g.cycle n b.property
    exact ⟨⟨b,l⟩,⟨⟨i,y,j,u,w,t⟩⟩⟩
  let path := Nat.rec (motive:=state) first (fun n x => Classical.choose (step n x))
  exact ⟨fun n => (path n).val,congrArg (fun y : state 0 => y.val)
    (show path 0=first by rfl),fun n => (path n).property,
    ⟨fun n => Classical.choice (Classical.choose_spec (step n (path n)))⟩⟩

theorem Flight.schedule (g : Flight c s v) (a : Placed s x) (σ : Processor driver) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      let y := play σ (Well.signal j v) (initial σ c x)
      (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧
        Linked σ c (15*n) (block s v n) (y (t n))) ∧
      (∀ n,Fires σ (observed s v n) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ observed s v n=true) := by
  obtain ⟨f,e,h,⟨z⟩⟩ := g.all a σ
  obtain ⟨j,q,w,⟨t,u⟩,r,p⟩ := Well.ledgerFrames (period:=15) z (fun n => (h n).wait (z n))
  rw [←e]
  refine ⟨j,q,w,⟨t,?_⟩,r,p⟩
  intro n
  obtain ⟨l,k,b⟩ := u n
  exact ⟨l,k,by rw [b];exact h n⟩

theorem Flight.sync (g : Flight c s v) (a : Placed s x) (σ : Processor driver) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      let y := play σ (Well.signal j v) (initial σ c x)
      (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧
        Linked σ c (15*n) (block s v n) (y (t n))) ∧
      (∀ n,
        let b := observed s v n
        (tape σ c x).length≤j n ∧ Fires σ b (y (j n)) ∧
        y (j n+1)=choose σ b (v n) (y (j n)) ∧
        ∀ k<15,detector.fires (readAt (block s v n) (v n) k) ↔
          k=13 ∧ (scanner σ).Mark (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ observed s v n=true) := by
  obtain ⟨j,h,w,t,r,p⟩ := g.schedule a σ
  refine ⟨j,h,w,t,?_,p⟩
  intro n
  have z : Well.signal j v (j n)=v n := by
    have l (m : Nat) : m≤j m := by
      induction m with
      | zero => omega
      | succ m ih => have := h _ _ (show m<m+1 by omega);omega
    rw [Bool.eq_iff_iff,Well.signal,List.any_eq_true]
    simp only [List.mem_range,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨k,_,b,y⟩
      have e : k=n := by
        rcases Nat.lt_trichotomy k n with u|u|u
        · have := h _ _ u;omega
        · exact u
        have := h _ _ u;omega
      exact e ▸ y
    intro y
    exact ⟨n,by have := l n;omega,rfl,y⟩
  refine ⟨generated (r n),r n,?_,?_⟩
  · rw [play,z,(r n).choice]
  intro k l
  rw [(g n k l).2,(r n).mark]

theorem Flight.ordinary (g : Flight c s unedited) (a : Placed s x) (σ : Processor driver) :
    let y := iterateSource CTS.next (initial σ c x)
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧
        Linked σ c (15*n) (run s (15*n)) (y (t n))) ∧
      (∀ n,(tape σ c x).length≤j n ∧ Fires σ (out s n) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ detector.fires (run s (due n))) ∧
      (∀ u,detector.fires (run s u) ↔ ∃ n,u=due n ∧ (scanner σ).Mark (y (j n))) := by
  obtain ⟨j,h,w,t,r,p⟩ := g.sync a σ
  have b : observed s unedited=out s := by
    funext n
    rw [observed,Harbor.normal,Harbor.probe,←run_add]
    rfl
  rw [Well.playNext] at t r p
  rw [b] at r p
  simp only [Harbor.normal] at t r
  have k (n i : Nat) (l : i<15) :
      detector.fires (run s (15*n+i)) ↔ i=13 ∧ out s n=true := by
    have q := (g n i l).2
    rw [b,Harbor.normal,readAt,Spring.replace,if_neg (show ¬unedited n=true by simp [unedited])] at q
    rw [run_add]
    split at q
    · subst i;exact q
    exact q
  refine ⟨j,h,w,t,fun n => ⟨(r n).1,(r n).2.1⟩,?_,?_⟩
  · intro i
    rw [p]
    apply exists_congr
    intro n
    rw [due,k n 13 (by decide)]
    simp
  intro u
  constructor
  · intro e
    have f := k (u/15) (u%15) (by omega)
    rw [show 15*(u/15)+u%15=u by omega] at f
    obtain ⟨q,z⟩ := f.mp e
    exact ⟨u/15,by unfold due;omega,(r _).2.1.mark.mpr z⟩
  rintro ⟨n,rfl,q⟩
  exact (k n 13 (by decide)).mpr ⟨rfl,(r n).2.1.mark.mp q⟩

end Rule30.Watched.Control.Seven.Edge.Quay

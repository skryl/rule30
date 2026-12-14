import Rule30.CompassDuplexClock

/-!
An 18-tick reset at the fixed station. The right exterior may be
infinite. Only the first three positive sites are constrained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex.Clock
open Quick.Decade (packed Matches one word cycle)

private theorem eight {x : Nat} (h : Quick.Ready x) {t : Nat} (ht : t≤8) :
    run (packed (wall 0) x) t=packed (wall t) (Quick.sweep x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have c : clock t=Quick.clock t :=
      (show ∀ j : Fin 8, clock j.val=Quick.clock j.val by decide) ⟨t,by omega⟩
    have ok : Matches (clock t,false) (Quick.sweep x t) := by
      simp only [Matches,c]
      by_cases e : t=7
      · rw [e,h.at7.1]
      rw [show Quick.clock t=true by unfold Quick.clock;simp;omega]
      rfl
    rw [run,ih (by omega),← restore t,one _ _ _ ok,Quick.sweep]
    rw [c]

private theorem ten {x : Nat} (h : Quick.Ready x) {t : Nat} (ht : t≤10) :
    run (packed (wall 8) x) t=packed (wall (8+t)) (word x cycle t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have c : clock (8+t)=Quick.Decade.clock t :=
      (show ∀ j : Fin 10, clock (8+j.val)=Quick.Decade.clock j.val by decide) ⟨t,by omega⟩
    have ok : Matches (clock (8+t),false) (word x cycle t) := by
      simp only [Matches,c]
      by_cases e : t=9
      · rw [e,(Quick.Decade.claim h).1]
      have u : ∀ j : Fin 9, Quick.Decade.clock j.val=true := by decide
      rw [show Quick.Decade.clock t=true from u ⟨_,by omega⟩]
      rfl
    rw [run,ih (by omega),← restore (8+t),one _ _ _ ok,word,c]
    rfl

private theorem during {x : Nat} (h : Quick.Ready x) {t : Nat} (ht : t≤18) :
    ∃ y, run (packed (wall 0) x) t=packed (wall t) y := by
  by_cases e : t≤8
  · exact ⟨_,eight h e⟩
  obtain ⟨u,rfl⟩ : ∃ u, t=8+u := ⟨t-8,by omega⟩
  rw [run_add,eight h (by decide),← Quick.next,ten (Quick.Ready.next h) (by omega)]
  exact ⟨_,rfl⟩

private theorem eighteen {x : Nat} (h : Quick.Ready x) :
    run (packed (wall 0) x) 18=packed (wall 0) (Quick.Decade.next (Quick.next x)) := by
  rw [show 18=8+10 by decide,run_add,eight h (by decide),← Quick.next,
    ten (Quick.Ready.next h) (by decide),phase (t:=8+10) (u:=0) (by decide)]
  rfl

private theorem nonempty {x : Nat} (h : Quick.Ready x) :
    ¬∀ i : Fin 3, (word x cycle 2).testBit i.val=false := by
  have a : ∀ y : Fin 32, Quick.Ready y.val →
      ¬∀ i : Fin 3, (word y.val cycle 2).testBit i.val=false := by decide +kernel
  let z : Fin 32 := ⟨x%32,Nat.mod_lt _ (by decide)⟩
  have b : Quick.Agree x z.val 5 := Quick.Agree.truncate x 5
  intro g
  apply a z
  · rw [Quick.Ready,← b 1 (by decide),← b 0 (by decide),← b 2 (by decide)]
    exact h
  intro i
  rw [← Quick.Decade.agree (n:=3) (t:=2) cycle b _ i.isLt,g i]

def code (x : Row) := StripBits.number (fun i => x (1+i)) 21

structure Starts (x : Row) : Prop where
  west : ∀ i : Nat, x (-↑i)=wall 0 i
  right : x 2=x 1
  low : x 1=false → x 3=false

variable {x : Row}

private theorem code.bit (x : Row) (i : Nat) (hi : i<21) :
    (code x).testBit i=x (1+i) :=
  StripBits.label _ _ _ hi

private theorem Starts.ready (h : Starts x) : Quick.Ready (code x) := by
  rw [Quick.Ready,code.bit _ _ (by decide),code.bit _ _ (by decide),code.bit _ _ (by decide)]
  exact ⟨h.right,h.low⟩

private theorem Starts.cone (h : Starts x) {t : Nat} (ht : t≤18) {j : Int} (hj : j≤3) :
    run x t j=run (packed (wall 0) (code x)) t j := by
  apply light_cone
  intro k _ hk
  by_cases e : k≤0
  · obtain ⟨i,rfl⟩ : ∃ i : Nat, k= -↑i := ⟨(-k).toNat,by omega⟩
    rw [h.west,Quick.Decade.west]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, k=1+↑i := ⟨(k-1).toNat,by omega⟩
  rw [Quick.Decade.east,code.bit _ _ (by omega)]

private theorem Starts.on (h : Starts x) {t : Nat} (ht : t≤18) (i : Nat) :
    run x t (-↑i)=wall t i := by
  obtain ⟨y,g⟩ := during h.ready ht
  rw [h.cone ht (by omega),g,Quick.Decade.west]

theorem Starts.ten (h : Starts x) : ¬∀ i : Fin 3, run x 10 (1+i.val)=false := by
  intro g
  apply nonempty (Quick.Ready.next h.ready)
  intro i
  have a := g i
  rw [h.cone (by decide) (by omega),show 10=8+2 by decide,run_add,
    eight h.ready (by decide),← Quick.next,Clock.ten (Quick.Ready.next h.ready) (by decide),
    Quick.Decade.east] at a
  exact a

theorem Starts.pass (h : Starts x) : Starts (run x 18) ∧ run x 18 1=true := by
  have e (i : Nat) (hi : i<3) :
      run x 18 (1+i)=(Quick.Decade.next (Quick.next (code x))).testBit i := by
    rw [h.cone (by decide) (by omega),eighteen h.ready,Quick.Decade.east]
  have g := (Quick.Decade.claim (Quick.Ready.next h.ready)).2
  have a : run x 18 1=true := (e 0 (by decide)).trans g.1
  have b : run x 18 2=true := (e 1 (by decide)).trans g.2.1
  exact ⟨⟨fun i => by rw [h.on (by decide),phase (t:=18) (u:=0) (by decide)],
    b.trans a.symm,fun q => by simp [a] at q⟩,a⟩

theorem Starts.stable (h : Starts x) (n : Nat) : Starts (run x (18*n)) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Nat.mul_succ,run_add]; exact ih.pass.1

theorem Starts.fixed (h : Starts x) (t i : Nat) :
    run x t (-↑i)=wall t i := by
  rw [show t=18*(t/18)+t%18 by omega,run_add,(h.stable _).on (by omega),
    phase (t:=t%18) (u:=18*(t/18)+t%18) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Duplex.Clock

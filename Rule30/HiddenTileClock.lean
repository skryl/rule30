import Rule30.HiddenTileReport

/-!
A fixed seven-site timing word is seen exactly once on each of the
eight installations. It enables one stationary test of the result,
with no externally timed observation.
-/
namespace Rule30.HiddenTile.Watch
open Ruler (frame)

def Marker (x : Row) (t : Nat) := ∀ i : Int, -7≤i → i<0 → run x t i=true

theorem gap : ∀ b c, ∀ u : Fin 7, 2≤u.val →
    ¬∀ k : Fin 6, k.val<u.val →
      braid (Cascade.labels b c) (15-u.val) (↑u.val-↑k.val-55)=true := by
  decide +kernel

theorem before (n : Nat) (a b c : Bool) (t : Nat) (ht : t<time n) :
    ¬Marker (board n a b c) t := by
  intro hit
  have g := layout n
  by_cases l : t+7≤time n
  · apply Station.noGap (Cascade.labels b c) t (-7-↑t-30-Phase.port n)
    intro k
    have h := hit (-7+↑k.val) (by omega) (by omega)
    rw [view _ _ _ _ _ (by omega) _ (by omega) (by omega),
      show -7+↑k.val-↑t-30-Phase.port n= -7-↑t-30-Phase.port n+↑k.val by omega] at h
    exact h
  by_cases e : t+1=time n
  · have z : run (board n a b c) (time n) (-3)=true :=
      (lower n a b c).ones (shield n a b c) _ (by decide) (by decide)
    rw [←e,run,step,localRule,hit _ (by omega) (by omega),hit _ (by omega) (by omega),
      Bool.true_or] at z
    exact Bool.false_ne_true z
  let u := time n-t
  have bounds : 2≤u ∧ u<7 := by unfold u;omega
  apply gap b c ⟨u,bounds.2⟩ bounds.1
  intro k hk
  change k.val<u at hk
  have h := hit (-1-↑k.val) (by omega) (by omega)
  rw [view _ _ _ _ _ (by omega) _ (by unfold u at hk;omega) (by omega),
    show -1-↑k.val-↑t-30-Phase.port n=↑u-↑k.val-55 by unfold u;omega] at h
  change braid (Cascade.labels b c) (15-u) (↑u-↑k.val-55)=true
  unfold braid lane clock at h ⊢
  rw [show (15-u)%17=t%17 by unfold Phase.transit at g;unfold u;omega]
  exact h

theorem lock (x : Row) (T : Nat) (pin : ∀ u, run x (T+u) (-7)=true)
    (ready : Marker x T) (t : Nat) (ht : T<t) : ¬Marker x t := by
  have one (i : Int) (l : -6≤i) (r : i≤ -2) : run x (T+1) i=false := by
    rw [run,step,localRule,ready _ (by omega) (by omega),ready _ (by omega) (by omega),
      Bool.true_or]
    rfl
  have two : run x (T+2) (-6)=true := by
    change localRule (run x (T+1) (-7)) (run x (T+1) (-6)) (run x (T+1) (-5))=true
    rw [pin,one _ (by decide) (by decide),one _ (by decide) (by decide)]
    rfl
  have mid (i : Int) (l : -5≤i) (r : i≤ -4) : run x (T+2) i=false := by
    change localRule (run x (T+1) (i-1)) (run x (T+1) i) (run x (T+1) (i+1))=false
    rw [one _ (by omega) (by omega),one _ (by omega) (by omega),one _ (by omega) (by omega)]
    rfl
  have stable (k : Nat) :
      run x (T+(3+k)) (-6)=false ∧ run x (T+(3+k)) (-5)=true := by
    induction k with
    | zero =>
      change localRule (run x (T+2) (-7)) (run x (T+2) (-6)) (run x (T+2) (-5))=false ∧
        localRule (run x (T+2) (-6)) (run x (T+2) (-5)) (run x (T+2) (-4))=true
      rw [pin,two,mid _ (by decide) (by decide),mid _ (by decide) (by decide)]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      let u := 3+k
      change localRule (run x (T+u) (-7)) (run x (T+u) (-6)) (run x (T+u) (-5))=false ∧
        localRule (run x (T+u) (-6)) (run x (T+u) (-5)) (run x (T+u) (-4))=true
      rw [pin,show run x (T+u) (-6)=false from ih.1,show run x (T+u) (-5)=true from ih.2]
      simp [localRule]
  intro bad
  by_cases e : t=T+1
  · rw [e] at bad
    exact Bool.false_ne_true ((one (-6) (by decide) (by decide)).symm.trans
      (bad _ (by decide) (by decide)))
  by_cases f : t=T+2
  · rw [f] at bad
    exact Bool.false_ne_true ((mid (-5) (by decide) (by decide)).symm.trans
      (bad _ (by decide) (by decide)))
  have z := (stable (t-(T+3))).1
  rw [show T+(3+(t-(T+3)))=t by omega] at z
  exact Bool.false_ne_true (z.symm.trans (bad _ (by decide) (by decide)))

theorem unique (n : Nat) (a b c : Bool) (t : Nat) :
    Marker (board n a b c) t ↔ t=time n := by
  have l := lower n a b c
  have g := shield n a b c
  have ready : Marker (board n a b c) (time n) := l.ones g
  constructor
  · intro h
    have x : ¬t<time n := fun e => before n a b c t e h
    have y : ¬time n<t := fun e =>
      lock _ _ (fun u => l.stripe g u (-7) (by decide)) ready t e h
    omega
  rintro rfl
  exact ready

def bit (i : Int) := if i<0 ∨ i=26 then true else lane false 15 (i-2)
def detector : Detector where
  start := -7
  pattern := List.ofFn fun i : Fin 34 => bit (-7+i.val)
  nonempty := by simp

theorem fires (x : Row) : detector.fires x ↔ ∀ i : Int, -7≤i → i≤26 → x i=bit i := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l r
    have z := h ⟨(i+7).toNat,by simp;omega⟩
    dsimp only at z
    rwa [show -7+↑(i+7).toNat=i by omega] at z
  intro h i
  have u : i.val<34 := i.isLt
  exact h _ (by omega) (by omega)

theorem exact (n : Nat) (a b c : Bool) (t : Nat) :
    detector.fires (run (board n a b c) t) ↔ t=time n ∧ a=false ∧ b=true ∧ c=false := by
  rw [fires]
  constructor
  · intro h
    have m : Marker (board n a b c) t := by
      intro i l r
      rw [h i l (by omega),bit,if_pos (.inl r)]
    have e := (unique n a b c t).mp m
    subst t
    refine ⟨rfl,?_⟩
    have z := h 26 (by decide) (by decide)
    rw [(sequence n a b c).2.2.2,bit,if_pos (.inr rfl)] at z
    simpa [and_assoc] using z
  rintro ⟨rfl,rfl,rfl,rfl⟩ i l r
  rw [bit]
  by_cases v : i<0
  · rw [if_pos (.inl v)]
    exact (unique n false true false _).mpr rfl _ l v
  by_cases u : i=26
  · rw [if_pos (.inr u),u]
    exact (sequence n false true false).2.2.2
  rw [if_neg (by omega)]
  exact fill n i (by omega) (by omega)

end Rule30.HiddenTile.Watch

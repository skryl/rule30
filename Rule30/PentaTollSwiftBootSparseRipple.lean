import Rule30.PentaTollSwiftBootSparseSearch
import Rule30.PentaTollSwiftBootSoloRippleRoute
import Rule30.PentaTollSwiftBootSoloRippleColumn

/-! A finite search over sparse inputs to the binary receiver.
At a failed prefix the physical eastern bound uses the final
upstream pickup on that candidate's own orbit. A fixed budget
that suffices for all horizons would give one finite patch
sustaining unbounded binary increment. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Binary
open Solo.Bounce.Pulse Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def patch (s : List Nat) : Row := fun i=>decide ((i-8).toNat∈s)
def install (w : List Bool) (s : List Nat) := Ripple.row (w.headD false) (patch s)
def check (w : List Bool) (s : List Nat) (n : Nat) := Ripple.Valid (install w s) (Ripple.code w) n
def collect (x : Row) : Nat → List (Bool × Bool)
  | 0 => []
  | n+1 => (x 4,Ripple.flag x)::collect (Ripple.next x) n

theorem readings (x : Row) (n : Nat) :
    (collect x n).length=n ∧ Ripple.levels x (collect x n) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,True.intro⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (Ripple.next x)
    rw [collect,List.length_cons,a,Ripple.levels]
    simp only [b,and_self]

def pass (w : List Bool) (s : List Nat) (n : Nat) :=
  Ripple.pass true (Ripple.code w) (collect (Ripple.trial n (w.headD false) (patch s)) n)

theorem verified (w : List Bool) (s : List Nat) (n : Nat) :
    pass w s n=true ↔ check w s n := by
  obtain ⟨a,b⟩ := readings (Ripple.trial n (w.headD false) (patch s)) n
  have g := Ripple.finite (w.headD false) (patch s) (collect (Ripple.trial n (w.headD false) (patch s)) n)
  rw [a] at g
  have f := Ripple.start (w.headD false) (patch s)
  have r := Ripple.reads f.1 (g.mp b) (Ripple.code w)
  rw [a,f.2.1] at r
  exact r.symm

theorem down (w : List Bool) : Sparse.Down (check w) := by
  intro s i j l h
  unfold check at h
  rw [show j=i+(j-i) by omega] at h
  exact ((Ripple.compose _ _ _ _).2.2.mp h).1

theorem collected {x y : Row} {n : Nat} (h : ∀j,j<2*n → Ripple.slot x j=Ripple.slot y j) :
    collect x n=collect y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have a : x 4=y 4 := h 0 (by omega)
    have b : Ripple.flag x=Ripple.flag y := h 1 (by omega)
    rw [collect,collect,a,b]
    have nextSlot (z : Row) (i : Nat) : Ripple.slot (Ripple.next z) i=Ripple.slot z (i+2) := by
      rw [Ripple.slot,Ripple.slot,Ripple.next,←run_add,show 139074+69537*i=69537*(i+2) by omega]
    apply congrArg (List.cons (y 4,Ripple.flag y))
    apply ih
    intro i l
    rw [nextSlot,nextSlot,h _ (by omega)]

theorem right (w : List Bool) (s : List Nat) (i : Int) (l : 8≤i) :
    install w s i=decide ((i-8).toNat∈s) := by
  rw [install,Ripple.row,Ripple.make,if_neg (by omega),if_neg (by omega),patch]

def lastDate (n : Nat) := 69537*(2*n-1)-344
def cut (w : List Bool) (n : Nat) (s : List Nat) :=
  if n=0 then 0 else (Reach.quick (install w s) (lastDate n) 220-7).toNat

theorem limit (w : List Bool) (n : Nat) (s : List Nat) :
    cut w n s≤69537*(2*n-1)-131 := by
  have := Reach.bounds (install w s) (lastDate n) 220
  have := (Reach.tight (install w s) (lastDate n) 220).2
  unfold cut lastDate at *
  split <;> omega

variable {u v : List Nat} {n : Nat}

theorem adapt (w : List Bool) (h : ∀i,i<cut w n u → (i∈u ↔ i∈v)) :
    check w u n ↔ check w v n := by
  by_cases z : n=0
  · subst n;exact iff_of_true True.intro True.intro
  rw [cut,if_neg z] at h
  have f : ∀i,i≤Reach.quick (install w u) (lastDate n) 220 → install w u i=install w v i := by
    intro i l
    by_cases e : 8≤i
    · rw [right _ _ _ e,right _ _ _ e,decide_eq_decide.mpr (h _ (by omega))]
    rw [install,install,Ripple.row,Ripple.row,Ripple.make,Ripple.make]
    split
    · rfl
    rw [if_pos (by omega),if_pos (by omega)]
  have s := Reach.screens (Int.le_refl 220) f
  have a := Ripple.start (w.headD false) (patch u)
  have b := Ripple.start (w.headD false) (patch v)
  have j (i : Nat) (l : i<2*n) : Ripple.slot (install w u) i=Ripple.slot (install w v) i := by
    cases i with
    | zero => exact a.2.2.trans b.2.2.symm
    | succ i =>
      exact ((Ripple.copySlot a.1 i).symm.trans
        (s.2.2 (Ripple.flight i) (by unfold Ripple.flight lastDate;omega) 220 (Int.le_refl _))).trans (Ripple.copySlot b.1 i)
  obtain ⟨e,g⟩ := readings (install w u) n
  have t : Ripple.levels (install w v) (collect (install w u) n) := by
    rw [collected j]
    exact (readings _ _).2
  have r := Ripple.reads a.1 g (Ripple.code w)
  have m := Ripple.reads b.1 t (Ripple.code w)
  rw [e,a.2.1] at r
  rw [e,b.2.1] at m
  exact r.trans m.symm

theorem localTest (w : List Bool) : Sparse.Local (check w) := by
  intro n
  exact ⟨69537*(2*n-1)-131,fun _ _ h=>adapt w (fun _ l=>h _ (Nat.lt_of_lt_of_le l (limit _ _ _)))⟩

def tree (w : List Bool) : Tree.Model where
  pass := pass w
  reach := cut w
  down := by
    intro s i j l h
    exact (verified _ _ _).mpr (down w _ _ _ l ((verified _ _ _).mp h))
  adapt := by
    intro n s t h
    rw [verified,verified]
    exact adapt w h

theorem search (w : List Bool) (k : Nat) :
    (∀n,(tree w).examine n k 0 []=true) ↔ ∃s : List Nat,s.length≤k ∧ ∀n,check w s n :=
  (tree w).equivalent _ (localTest w) (verified w) k

theorem allTime {w : List Bool} {k : Nat} (e : w≠[])
    (g : ∀n,(tree w).examine n k 0 []=true) :
    ∃s : List Nat,s.length≤k ∧ (∀n,check w s n) ∧
      (∀r,∃j,2*r<(Ripple.pending (install w s) (Ripple.code w) j).length) ∧
      (∀i : Int,-6≤i → i≤6 → Eye.Changing (install w s) i) ∧ Eye.Changing (install w s) 220 := by
  obtain ⟨s,l,h⟩ := (search w k).mp g
  have a := Ripple.start (w.headD false) (patch s)
  have c := Ripple.columns a.1 a.2.1 e h
  exact ⟨s,l,h,Ripple.storage a.1 a.2.1 e h,c.1,c.2.1⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Binary

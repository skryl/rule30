import Rule30.HiddenTileHollySixteenTenTagSuppress

/-! The single change can be made after arbitrarily many complete
laps of either recurrent tape. All other cells and subsequent
controls are untouched. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
open Count (anchor found)

def lap (n : Nat) := 39789*n
def startAt (n : Nat) := lap n+26526
def editAt (n : Nat) := startAt n+13024
def nextAt (n : Nat) := startAt n+period
def patch (x : Row) (n : Nat) := flip (run x (editAt n)) 104
def after (x : Row) (n : Nat) := run (patch x n) 239
def changed (x : Row) (n t : Nat) :=
  if t<editAt n then run x t else run (patch x n) (t-editAt n)
def fires (x : Row) (n t : Nat) :=
  ∀u,u<4096 → changed x n (t+u) sensor=beat 15 u

variable {x : Row} {b : Bool} {n t : Nat}

theorem alive (b : Bool) : ¬stops (product b) := by unfold stops;decide +revert +kernel
theorem halt (b : Bool) : stops (remaining b) ∧ deadline (remaining b)=b.toNat := by
  unfold stops;decide +revert +kernel

theorem repeated (g : Present x (supply 0) (product b)) (n : Nat) :
    Present (run x (lap n)) (supply 0) (product b) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have h := running ih 3
    have p : position (product b) 3=product b :=
      (by decide +kernel : ∀v : Bool,position (product v) 3=product v) b
    rw [p,show (3:Nat)=0+3 by rfl,repeats] at h
    rw [lap,Nat.mul_succ,run_add]
    exact h

theorem atWrite (g : Present x (supply 0) (product b)) (n : Nat) :
    Present (run x (startAt n)) (turn 2 (supply 0)) (record b) := by
  have h := ready (repeated g n) 2
  rw [(by decide +kernel : ∀v : Bool,position (product v) 2=record v) b,
    show 2+1=0+3 by decide,repeats] at h
  rw [startAt,run_add]
  exact h

theorem bit (g : Present x (supply 0) (product b)) (n : Nat) :
    run x (editAt n) 104=b ∧ patch x n 104=(!b) := by
  have e := rawBit (atWrite g n)
  rw [←run_add] at e
  exact ⟨e,by rw [patch,flip,if_pos rfl,editAt,e]⟩

theorem unchanged (x : Row) (n : Nat) (j : Int) (h : j≠104) :
    patch x n j=run x (editAt n) j := by rw [patch,flip,if_neg h]

theorem suppressed (g : Present x (supply 0) (product b)) (n : Nat) :
    Present (after x n) (supply 0) (remaining b) := by
  have h := edited (atWrite g n)
  rw [resumed,altered,←run_add] at h
  exact h

theorem normal (g : Present x (supply 0) (product b)) (n : Nat) :
    Present (run x (nextAt n)) (supply 0) (product b) := by
  rw [nextAt,run_add]
  exact unedited (atWrite g n)

theorem history (h : t<nextAt n) :
    changed x n t sensor=run x t sensor := by
  rw [changed]
  split
  · rfl
  rename_i l
  let u := t-editAt n
  have a : run (patch x n) u sensor=run (run x (editAt n)) u sensor := by
    apply light_cone
    intro j _ q
    exact unchanged _ _ _ (by unfold sensor u at q;unfold editAt nextAt period at *;omega)
  rw [←run_add,show editAt n+u=t by unfold u;omega] at a
  exact a

theorem future (x : Row) (n t : Nat) :
    changed x n (nextAt n+t)=run (after x n) t := by
  rw [changed,if_neg (by unfold nextAt editAt period;omega),
    show nextAt n+t-editAt n=239+t by unfold nextAt editAt period;omega,
    run_add,after]

theorem difference (g : Present x (supply 0) (product b)) (n t : Nat) :
    changed x n t sensor≠run x t sensor ↔
      ∃k,t=nextAt n+monitor k ∧ b.toNat≤k := by
  by_cases p : t<nextAt n
  · rw [history p]
    simp only [ne_eq,not_true_eq_false,false_iff]
    rintro ⟨k,h,_⟩;omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [future,run_add,trace (suppressed g n) (normal g n)]
  simp only [classification,(halt b).1,(halt b).2,alive,ne_eq,Nat.add_left_cancel_iff]
  simp

theorem first (g : Present x (supply 0) (product b)) (n : Nat) :
    let loss := nextAt n+monitor b.toNat
    changed x n loss sensor=false ∧ run x loss sensor=true ∧
      ∀t,t<loss → changed x n t sensor=run x t sensor := by
  have u := (alarm (suppressed g n) b.toNat).mpr
    ((classification _ _).mpr ⟨(halt b).1,Nat.le_of_eq (halt b).2⟩)
  have v := (difference g n _).mpr ⟨b.toNat,rfl,Nat.le_refl _⟩
  dsimp only
  rw [future,u]
  refine ⟨rfl,?_,?_⟩
  · rw [future,u] at v
    exact (by decide : ∀w : Bool,false≠w → w=true) _ v
  intro t h
  apply Decidable.byContradiction
  intro e
  obtain ⟨k,rfl,q⟩ := (difference g n t).mp e
  unfold monitor at h
  omega

theorem earlier (g : Present x (supply 0) (product b)) (h : t<nextAt n) :
    ¬fires x n t := by
  intro f
  by_cases p : nextAt n+653≤t+4096
  · let s := nextAt n+512-t
    obtain ⟨u,z⟩ := Count.anyHigh s
    have q := f (s+u.val) (by unfold s;omega)
    rw [show t+(s+u.val)=nextAt n+(512+u.val) by unfold s;omega,
      future,z] at q
    have d := quiet (suppressed g n) 0 u
    rw [Nat.mul_zero,Nat.zero_add] at d
    rw [d] at q
    contradiction
  have m : found x t := by
    intro u l
    rw [←(first g n).2.2 (t+u) (by unfold monitor;omega)]
    exact f u l
  obtain ⟨_,_,a,_⟩ := (signalStops g t).mp m
  exact alive b a

theorem detector (g : Present x (supply 0) (product b)) (n t : Nat) :
    fires x n t ↔ ∃k,t=nextAt n+anchor k ∧ b.toNat≤k := by
  by_cases p : t<nextAt n
  · rw [iff_false_intro (earlier g p),false_iff]
    rintro ⟨k,h,_⟩;omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  have e : fires x n (nextAt n+u) ↔ found (after x n) u := by
    simp only [fires,found,Nat.add_assoc,future]
  rw [e,signalStops (suppressed g n)]
  simp only [(halt b).1,(halt b).2,true_and,Nat.add_left_cancel_iff]

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin

import Rule30.QuickChimeTag

/-! An information bound for the certified observation contract.
Here any unspecified part of the column may take arbitrary values.
This lower bound uses no hypothesis that the completions themselves
are Rule 30 orbits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

abbrev Column := Nat → Row
abbrev Message := Nat → Bool
def wanted (b : Message) := ∃k,b k=true ∧ b (k+1)=true
def scan (n : Nat) (p : (Fin n → Bool) → Prop) (r : Column) (t : Nat) :=
  p (fun i => r (t+i.val) sensor)
def exactFor (n : Nat) (p : (Fin n → Bool) → Prop) :=
  ∀ (r : Column) (b : Message),Signals r b →
    ((∃t,scan n p r t) ↔ wanted b)

def trial (b : Message) (u : Nat) : Row := fun _ =>
  let k := (u-9184)/149221
  if anchor k≤u then wave (b k) (u-anchor k) else false

theorem trialSpec (b : Message) : Signals (trial b) b := by
  intro k t l
  change trial _ _ _=_
  have i : (anchor k+t-9184)/149221=k := by unfold anchor period;omega
  simp only [trial,i]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

theorem marks (i : Nat) {a b : Bool} (h : wave a i≠wave b i) :
    i=44 ∨ i=46 ∨ i=48 := by
  by_cases z : i<53
  · have e : ∀a b,∀j : Fin 53,wave a j.val≠wave b j.val →
        j.val=44 ∨ j.val=46 ∨ j.val=48 := by decide +kernel
    exact e a b ⟨i,z⟩ h
  exact False.elim (h ((tail a i (by omega)).trans (tail b i (by omega)).symm))


def twinsOnly (k : Nat) := decide (k≤1)
def single (i k : Nat) := decide (k=i)

theorem separated (u i : Nat) (a : i≤1)
    (h : trial twinsOnly u sensor≠trial (single i) u sensor) :
    (i=1 ∧ u≤9232) ∨ (i=0 ∧ 158449≤u) := by
  let k := (u-9184)/149221
  have e : anchor k≤u := by
    apply Classical.byContradiction
    intro g
    unfold k at g
    exact h (by simp only [trial,if_neg g])
  have p : wave (twinsOnly k) (u-anchor k)≠wave (single i k) (u-anchor k) := by
    have e' := e
    unfold k at e'
    simp only [trial,if_pos e'] at h
    exact h
  have m : twinsOnly k≠single i k := fun v => p (by rw [v])
  have x := marks _ p
  simp only [twinsOnly,single,ne_eq,decide_eq_decide] at m
  unfold anchor period at x e
  omega


theorem misses (i : Nat) : ¬wanted (single i) := by
  rintro ⟨j,p,q⟩
  simp only [single,decide_eq_true_eq] at p q
  omega

theorem crucial {n t : Nat} {p : (Fin n → Bool) → Prop} (e : exactFor n p)
    (h : scan n p (trial twinsOnly) t) (i : Nat) :
    ∃j : Fin n,trial twinsOnly (t+j.val) sensor≠trial (single i) (t+j.val) sensor := by
  apply Classical.byContradiction
  intro a
  have w : (fun j : Fin n => trial twinsOnly (t+j.val) sensor) =
      (fun j : Fin n => trial (single i) (t+j.val) sensor) := by
    funext j
    exact Classical.byContradiction (fun u => a ⟨j,u⟩)
  unfold scan at h
  rw [w] at h
  exact misses i ((e _ _ (trialSpec (single i))).mp ⟨t,h⟩)

theorem bounds {n t : Nat} {p : (Fin n → Bool) → Prop} (e : exactFor n p)
    (h : scan n p (trial twinsOnly) t) : t≤9232 ∧ 158449<t+n := by
  obtain ⟨j,f⟩ := crucial e h 1
  obtain ⟨k,g⟩ := crucial e h 0
  have q := separated _ _ (by decide : 1≤1) f
  have r := separated _ _ (by decide : 0≤1) g
  omega


theorem minimum {n : Nat} {p : (Fin n → Bool) → Prop} (e : exactFor n p) :
    149218≤n := by
  obtain ⟨t,q⟩ := (e _ _ (trialSpec twinsOnly)).mpr ⟨0,rfl,rfl⟩
  have s := bounds e q
  omega

def mask (w : Fin 149218 → Bool) : Prop :=
  tests (fun i => if l : i<149218 then w ⟨i,l⟩ else false)

theorem fits (r : Column) (t : Nat) : scan 149218 mask r t ↔ hear r t := by
  simp only [scan,mask,tests,hear,dif_pos (by decide : 0<149218),dif_pos (by decide : 149217<149218),
    dif_pos (by decide : 60562<149218),dif_pos (by decide : 60590<149218),
    dif_pos (by decide : 60599<149218)]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [dif_pos (by have := extent _ l;omega)]

theorem sharp : exactFor 149218 mask := by
  intro r b g
  simp only [fits,test g]
  constructor
  · rintro ⟨_,i,_,p,q⟩
    exact ⟨i,p,q⟩
  rintro ⟨i,p,q⟩
  exact ⟨_,i,rfl,p,q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear

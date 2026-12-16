import Rule30.DoubleRelayBobbinTrackPostBeamSwitch

/-! Forcing prescribed cells low during a run. Once the easternmost
change is made, subsequent interventions strictly west of that ray
cannot remove it. No unperturbed continuation is supplied to the gate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
set_option Elab.async false

abbrev Mask := Nat → Row

def clear (m : Mask) (t : Nat) (x : Row) : Row :=
  fun a => if m t a then false else x a

def trial (x : Row) (m : Mask) : Nat → Row
  | 0 => clear m 0 x
  | t+1 => clear m (t+1) (Rule30.step (trial x m t))

def detected (y : Nat → Row) (q d k : Nat) :=
  ∃j,j≤wait q d ∧ (y (date q d k false+j) (post q d k false-1)=true ∨
    y (date q d k false+j) (post q d k false)=true)

variable {x : Row} {m : Mask} {s t v T q d k : Nat}

/-- Any intervention on a genuinely low site is ineffective until
a disturbance reaches that site from farther east. -/
theorem keep (low : ∀v, v≤T → ∀a : Int,(v:Int)-↑s<a → m v a=true → run x v a=false)
    (l : t≤T) : ∀a : Int,(t:Int)-↑s<a → trial x m t a=run x t a := by
  induction t with
  | zero =>
    intro a e
    cases h : m 0 a
    · simp [trial,clear,h,run]
    rw [low _ l _ e h,trial,clear,if_pos h]
  | succ t ih =>
    intro a e
    cases h : m (t+1) a
    · rw [trial,clear,if_neg (by simp [h]),run,Rule30.step,Rule30.step,
        ih (by omega) _ (by omega),ih (by omega) _ (by omega),ih (by omega) _ (by omega)]
    rw [low _ l _ e h,trial,clear,if_pos h]

theorem undisturbed (low : ∀v,∀a,m v a=true → run x v a=false) :
    trial x m=run x := by
  funext t a
  exact keep (s:=t+(-a).toNat+1) (fun v _ a _ h => low v a h) (Nat.le_refl _) a (by omega)

theorem persists (h : m t (↑t-↑s)=true) (u : run x t (↑t-↑s)=true)
    (low : ∀v, v≤T → ∀a : Int,(v:Int)-↑s<a → m v a=true → run x v a=false)
    (single : ∀v,t<v → v≤T → m v (↑v-↑s)=false)
    (l : t≤v) (r : v≤T) : Rightmost (trial x m v) (run x v) (↑v-↑s) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero =>
    refine ⟨?_,keep low r⟩
    rw [Nat.add_zero,u]
    cases t <;> simp only [trial,clear,if_pos h] <;> decide
  | succ n ih =>
    refine ⟨?_,keep low r⟩
    have g := (ih (by omega) (by omega)).next
    rw [show (↑(t+n:Nat):Int)-↑s+1=↑(t+(n+1):Nat)-↑s by omega] at g
    rw [Nat.add_succ,trial,clear,run]
    split
    · rename_i a
      exact False.elim (Bool.false_ne_true ((single _ (by omega) r).symm.trans a))
    exact g.1

def Pause (m : Mask) (q d k : Nat) :=
  ∀j,0<j → j≤wait q d → ∀a,m (date q d k false+j) a=false

theorem Pause.schedule (h : Pause m q d k) (x : Row) {j : Nat} (l : j≤wait q d) :
    trial x m (date q d k false+j) = run (trial x m (date q d k false)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext a
    rw [Nat.add_succ,trial,clear,ih (by omega),run]
    split
    · rename_i p
      exact False.elim (Bool.false_ne_true ((h _ (by omega) l a).symm.trans p))
    rfl

theorem Pause.equiv (h : Pause m q d k) (x : Row) :
    detected (trial x m) q d k ↔
      heard (trial x m (date q d k false)) (date q d k false) q d k := by
  rw [detected,heard,Latch.Duo.East.Blank.seen,Nat.sub_self]
  exact exists_congr fun j => and_congr_right fun l => by rw [Nat.zero_add,h.schedule _ l]

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam

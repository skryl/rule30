import Rule30.TrackLyricWestProbeDrum

/-! Two three-color latches compare elapsed intervals. The first is
sampled by the anchor pulse. Every occupied echo samples the second.
The last completed lane, recognized locally, enables the report. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1500

def hold (pulse : Nat → Bool) (colors : Nat → Color) : Nat → Color
  | 0 => if pulse 0 then colors 0 else 0
  | t+1 => if pulse (t+1) then colors (t+1) else hold pulse colors t
def finish (f : Nat → Pair) (D t : Nat) :=
  match source f D t with
  | some v => v.last
  | none => false
def test (f : Nat → Pair) (D t : Nat) :=
  let first := port .anchor f D
  let a := hold first (dial (finish f D)) t
  let b := hold (port .occupied f D) (dial first) t
  port .done f D t && decide (a=b)
def view (v : List Pair) (i : Nat) := v[i]?.getD blank
def signal (v : List Pair) (t : Nat) := test (view v) v.length t

variable {pulse : Nat → Bool} {s t d H D : Nat} {f : Nat → Pair}

theorem saved (a : pulse s=true) (q : ∀j,pulse j=true → j≤s)
    (l : s≤t) (v : Nat → Color) :
    hold pulse v t=v s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction n with
  | zero => cases s <;> rw [Nat.add_zero,hold,if_pos a]
  | succ n ih =>
    have b : pulse (s+n+1)≠true := fun g => Nat.not_lt_of_ge (q _ g) (by omega)
    rw [←Nat.add_assoc,hold,if_neg b,ih]

theorem inputEnd (f : Nat → Pair) (l : 0<D) : hit (finish f D) D := by
  intro t
  cases t with
  | zero => simp [finish,source,Nat.ne_of_lt l]
  | succ t =>
    by_cases h : t<D
    · rw [finish,source,if_pos h];simp
    rw [finish,source,if_neg h];simp;omega

theorem lastPair (v : Slice) (n : Nat) :
    top v n≤n ∧ (0<top v n → v (top v n)≠blank) ∧
    ∀j,j≤n → v j≠blank → j≤top v n := by
  induction n with
  | zero => simp [top]
  | succ n ih =>
    rw [top]
    split
    next h =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro j l u
      have g : j≠n+1 := by intro e;rw [e] at u;contradiction
      exact ih.2.2 j (by omega) u
    next h => exact ⟨Nat.le_refl _,fun _ => h,fun _ a _ => a⟩

theorem latest (d : 0<D) (q : 0<H) (g : H=top (record f (D-1)) (D-1)) :
    H<D ∧ port .occupied f D (D+2*H)=true ∧
      ∀j,port .occupied f D j=true → j≤D+2*H := by
  obtain ⟨l,b,e⟩ := lastPair (record f (D-1)) (D-1)
  rw [←g] at l b e
  refine ⟨by omega,(received ..).mpr ⟨H,by omega,rfl,b q⟩,?_⟩
  intro j h
  obtain ⟨r,m,a,v⟩ := (received ..).mp h
  have := e r (by omega) v
  omega

theorem report (e : D=3*2^d) (q : 2*2^d<H) (g : H=top (record f (D-1)) (D-1))
    (t : Nat) :
    test f D t=true ↔ t=D+2*(D-1) ∧
      (2*(2*2^d)).log2%3=(2*(H-2*2^d)).log2%3 := by
  have p := Nat.two_pow_pos d
  have z : 0<D := by omega
  have a : hit (port .anchor f D) (D+2*(2*2^d)) := by
    rw [e];exact anchor f d
  obtain ⟨l,y,k⟩ := latest z (by omega) g
  rw [test,Bool.and_eq_true,done f z,decide_eq_true_eq]
  apply and_congr_right
  intro h
  rw [saved ((a _).mpr rfl) (fun j m => Nat.le_of_eq ((a _).mp m)) (by omega),
    saved y k (by omega),Fin.ext_iff,readout (inputEnd f z),
    show D+2*H=D+2*(2*2^d)+2*(H-2*2^d) by omega,readout a]

end Rule30.TrackLyric.West.Probe.Sync.Relay

import Rule30.LampStopQuintWakeRippleClose

/-!
Observe the stationary column continuously through a one-cell
control experiment. The temporal window can straddle the instant
of the intervention. The proof excludes those earlier windows too.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter.Shift
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def edited (x : Row) (t : Nat) (j : Int) (u : Nat) : Bool :=
  if u<t then run x u 0 else run (flip (run x t) j) (u-t) 0

def FirstEdit (x : Row) (t : Nat) (j : Int) (s : Nat) :=
  hit (edited x t j) s ∧ ∀r<s,¬hit (edited x t j) r

variable {x : Row} {c d : Bool} {T t s : Nat} {j : Int}

theorem early (h : AtPort x T c) (l : t+10≤T) (e : 20<j) (q : s<t+10) :
    ¬hit (edited (close T x) t j) s := by
  intro g
  apply h.early (t:=s) (by omega)
  intro i
  have a := g i
  dsimp only at a ⊢
  rw [edited] at a
  split at a
  · exact a
  rename_i u
  have z : ∀k<j,flip (run (close T x) t) j k=run (close T x) t k := by
    intro k r
    rw [flip,decide_eq_false (by omega),Bool.xor_false]
  rwa [sameWest j z _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega)] at a

theorem later (h : AtPort x T c) (l : t+10≤T) (a : (t+10)%12=0) (e : 20<j) (u : Nat) :
    hit (edited (close T x) t j) (t+10+u) ↔
      hit (fun v => run (close (T-(t+10)) (run (flip (run x t) j) 10)) v 0) u := by
  unfold hit
  apply forall_congr'
  intro i
  rw [edited,if_neg (by omega),
    show t+10+u+i.val-t=10+(u+i.val) by omega,run_add,changed h l a (by omega)]

theorem report (h : AtPort x T c) (l : t+10≤T) (a : (t+10)%12=0) (e : 20<j)
    (z : AtPort (run (flip (run x t) j) 10) (T-(t+10)) d) :
    (∃s,hit (edited (close T x) t j) s) ↔ d=true := by
  rw [←z.signal,rings]
  constructor
  · rintro ⟨u,r⟩
    have q : t+10≤u := Nat.le_of_not_gt (fun p => early h l e p r)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le q
    exact ⟨v,(later h l a e v).mp r⟩
  rintro ⟨v,r⟩
  exact ⟨_,(later h l a e v).mpr r⟩

theorem first (h : AtPort x T c) (l : t+10≤T) (a : (t+10)%12=0) (e : 20<j)
    (z : AtPort (run (flip (run x t) j) 10) (T-(t+10)) d) :
    FirstEdit (close T x) t j s ↔ d=true ∧ s=T+172 := by
  by_cases q : s<t+10
  · exact iff_of_false (fun u => early h l e q u.1) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  rw [show t+10+v=T+172 ↔ v=T-(t+10)+172 by omega,←z.event,
    FirstEdit,First,later h l a e]
  apply and_congr_right
  intro _
  constructor
  · intro r p k g
    exact r _ (by omega) ((later h l a e p).mpr g)
  intro r p k g
  have u : t+10≤p := Nat.le_of_not_gt (fun m => early h l e m g)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le u
  exact r _ (by omega) ((later h l a e b).mp g)

end Rule30.LampStop.Quint.Wake.Meet.Filter.Shift

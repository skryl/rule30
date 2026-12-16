import Rule30.TagRelayApexShuttleRetention

/-! Clear one live crossing while the second X is still in storage.
The new first digit becomes X. The second digit stays X and every
subsequent visit follows the live XX orbit. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
open Serial (Edits)
set_option Elab.async false

def clearAt (p : Nat) : Edits := fun n => if n=p then some false else none
def override (v : Word) (p : Nat) := state (jobs v) waiting (clearAt p)

theorem undisturbed (v : Word) (p n : Nat) (l : n≤p) : override v p n=label v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_step,act,←ih (by omega)]
    rw [override,state,clearAt,if_neg (by omega)]
    rfl

theorem subsequent (v : Word) (p n : Nat) (l : p<n) :
    override v p (n+1)=act (jobs v n) (override v p n) := by
  rw [override,state,clearAt,if_neg (by omega)]
  rfl

variable {l m r : Nat}

theorem replace_mark (l m r : Nat) (a : second r=1) :
    override (records r m l) (mark r m) (mark r m+1)=spins (finish 1 false) (rewind l) := by
  have v : mark r m<(records r m l).length := by rw [tail_length];omega
  have u : override (records r m l) (mark r m) (mark r m)=stored false := by
    rw [undisturbed _ _ _ (Nat.le_refl _),held _ _ _ _ (Nat.le_refl _),a]
    rfl
  change state _ _ _ _=_ at u
  rw [override,state,clearAt,if_pos rfl,loader _ _ v,u]
  change choose (key _ _ _) (arrive (stored false) false)=_
  rw [alternative,tail_length,Nat.add_sub_cancel_left]

theorem retained_after (l m r : Nat) (a : second r=1) (j : Nat) (h : j≤l) :
    override (records r m l) (mark r m) (mark r m+1+j)=
      spins (spins (finish 1 false) (rewind l)) j := by
  induction j with
  | zero => exact replace_mark _ _ _ a
  | succ j ih =>
    have d := clear_spins _ (clear_spins _ (show Clear (finish 1 false) by decide) (rewind l)) j
    rw [←Nat.add_assoc,subsequent _ _ _ (by omega),ih (by omega),
      loader _ _ (by rw [tail_length];omega),after _ _ h,use_key _ _ _ _ d.1]
    rfl

theorem replaced (l m r : Nat) (a : second r=1) :
    let v := records r m l
    override v (mark r m) v.length=8 := by
  dsimp only
  rw [tail_length,retained_after _ _ _ a _ (Nat.le_refl _),returned]
  rfl

theorem pair_stable (n : Nat) : Stable (pops (pair false false) n) := by
  induction n with
  | zero => exact Or.inr (Or.inl rfl)
  | succ n ih => rw [pops];exact stable_next ih

theorem adjusted (l m r : Nat) (a : second r=1) (k : Nat) :
    let v := records r m l
    let n := v.length+k
    let i := override v (mark r m) n
    used (cursor v n) i=true ∧ fifo (cursor v n) i=pops (pair false false) k := by
  apply continues _ _ _ _ _ (fun j _ => pair_stable j)
  · rw [replaced _ _ _ a]
    exact ⟨rfl,rfl⟩
  intro n h
  rw [tail_length] at h
  exact subsequent _ _ _ (by omega)

theorem immune (l m r : Nat) (a : second r=1) (n : Nat) :
    override (records r m l) (mark r m) n≠5 := by
  by_cases u : n≤mark r m
  · rw [undisturbed _ _ _ u]
    exact (before _ _ (by rw [tail_length];omega)).2
  by_cases q : n<(records r m l).length
  · rw [tail_length] at q
    let j := n-(mark r m+1)
    have p : n=mark r m+1+j := by unfold j;omega
    rw [p,retained_after _ _ _ a _ (by omega)]
    exact (clear_spins _ (clear_spins _ (show Clear (finish 1 false) by decide) _) _).2
  let k := n-(records r m l).length
  have p : n=(records r m l).length+k := by unfold k;omega
  rw [p]
  have z := adjusted l m r a k
  intro h
  have e := (empty_iff _ _ z.1).mp h
  rw [z.2] at e
  have f : ∀u v : Bool,∀j : Nat,(pops (pair u v) j).ones≠[] := by
    intro x y j
    induction j generalizing x y with
    | zero => exact fun t => List.noConfusion t
    | succ j ih => rw [pop_first,Shuttle.rotate];exact ih _ _
  exact f _ _ _ e

end Rule30.TagRelay.Apex.Pin.Shuttle.Load

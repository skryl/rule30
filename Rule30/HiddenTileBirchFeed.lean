import Rule30.HiddenTileBirchContact

/-! The inverse is triangular from east to west. It defines a
single initial row even for an infinite assignment of jobs.
Periodicity of the western exterior needs an additional argument. -/
namespace Rule30.HiddenTile.Birch
open Restart (ladder rewind under gap pause edge Matches)

theorem sameLadder {u v : Nat → Bool} (p n : Nat) (h : ∀ k,k<n → u k=v k) :
    ladder p u n=ladder p v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ladder,ladder,ih (fun k l => h _ (by omega)),h _ (by omega)]

theorem sameRewind {u v : Nat → Bool} (c : Nat → Nat) (t d i : Nat)
    (h : ∀ k,k≤i → u k=v k) : rewind c t d u i=rewind c t d v i := by
  induction d generalizing t i with
  | zero => exact h _ (by omega)
  | succ d ih =>
    rw [rewind,rewind]
    exact congrArg Prod.fst (sameLadder (c t) (i+1) (u:=rewind c (t+1) d u)
      (v:=rewind c (t+1) d v) (fun k l => ih _ _ (fun m g => h _ (by omega))))

theorem sameUnder {x y : Row} (c : Nat → Nat) (j : Int) (d : Nat) (i : Int)
    (l : i<j-↑d) (h : ∀ k,i+↑d≤k → k<j → x k=y k) :
    under c j d x i=under c j d y i := by
  unfold under
  exact sameRewind _ _ _ _ (fun k g => h _ (by omega) (by omega))

theorem samePlant {x y : Row} (a b : Bool) (i : Int)
    (h : ∀ k,i+↑period≤k → k<4789 → x k=y k) :
    plant a b x i=plant a b y i := by
  rw [plant,plant]
  split
  · rename_i p
    apply sameUnder _ _ _ _ (by omega)
    intro m g _
    rw [mouth,mouth]
    split
    · rename_i u
      exact sameUnder _ _ _ _ u (fun k v q => h _ (by unfold period;omega) (by omega))
    rfl
  rfl

abbrev Feed := Nat → Job

def grow (f : Feed) (n : Nat) : Nat → Row
  | 0 => stripe
  | k+1 => plant (f n).1 (f n).2 (grow f (n+1) k)

theorem stable (f : Feed) (n r s : Nat) (i : Int)
    (m : i<4789) (p : 4789-i≤↑r) (q : 4789-i≤↑s) :
    grow f n r i=grow f n s i := by
  induction r generalizing n s i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [grow,grow]
      apply samePlant
      intro k a b
      have u : (1:Int)≤↑period := by decide
      exact ih _ _ _ b (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row :=
  fun i => if i<4789 then grow f n (4789-i).toNat i else false

def Aligned (x : Row) (f : Feed) (n : Nat) := Matches x (supply f n) 4800

variable {x : Row} {f : Feed} {n : Nat}

theorem Aligned.ready (s : Aligned x f n) :
    Ready x (f n).1 (f n).2 (supply f (n+1)) := by
  intro i l
  rw [s i l,supply,if_pos (by omega)]
  rw [stable f n _ ((4789-i).toNat+1) i (by omega) (by omega) (by omega),grow]
  apply samePlant
  intro k a b
  rw [supply,if_pos b]
  exact stable _ _ _ _ _ b (by omega) (by omega)

theorem Aligned.next (s : Aligned x f n) :
    Aligned (run x period) f (n+1) := s.ready.next

theorem Aligned.later (s : Aligned x f n) (j : Nat) :
    Aligned (run x (period*j)) f (n+j) := by
  induction j with
  | zero => simpa using s
  | succ j ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next

theorem live (f : Feed) (n : Nat) : Aligned (supply f n) f n :=
  fun _ _ => rfl

theorem waiting (f : Feed) (n : Nat) : Warm (supply f n) := by
  obtain ⟨u,v,g,e⟩ := warm [f n]
  refine ⟨u,v,?_,e⟩
  intro i l
  rw [(live f n).ready _ (by omega),plant,if_neg (by omega)]
  have h := g i l
  rwa [chain,plant,if_neg (by omega)] at h

theorem Aligned.reports (s : Aligned x f n) (k t : Nat) (l : t<period) :
    detector.fires (run x (period*k+t)) ↔ hit (f (n+k)).1 (f (n+k)).2 t := by
  rw [run_add]
  exact (s.later k).ready.reports (waiting _ _) t l

end Rule30.HiddenTile.Birch

import Rule30.DoubleRelayBobbinTrackPostFlashAge
import Rule30.DoubleRelayBobbinTrackPostFlashAlarm

/-! A finite transducer on the path. Each stop reads two raw samples
and may overwrite a register. Only the initial clock residue matters.
A stationary four-cell wakeup handles even an arbitrarily early start. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

abbrev Phase := Fin 13
abbrev Data := Option Phase
abbrev State := Phase × Data

def stamp (i : Nat) : Phase := ⟨i%13,by omega⟩

def wait (p : Phase) (d : Nat) := stamp (p.val+d)

theorem stamp_wait (i d : Nat) : wait (stamp i) d=stamp (i+d) := by
  apply Fin.ext; simp only [wait,stamp]; omega

def update (z : State) (a b : Bool) : State :=
  (wait z.1 25, if a || b then z.2 else some z.1)

def read (s : Nat → Bool) (p : Phase) (r : Data) : Nat → State
  | 0 => (p,r)
  | m+1 => update (read s p r m) (s (25*m)) (s (25*m+1))

variable {x : Row} {n L t i j m cut : Nat} {s : Nat → Bool}

theorem clock (s : Nat → Bool) (i : Nat) (r : Data) (m : Nat) :
    (read s (stamp i) r m).1=stamp (i+25*m) := by
  induction m with
  | zero => simp [read]
  | succ m ih =>
    simp only [read,update,ih,stamp_wait]
    rw [show i+25*m+25=i+25*(m+1) by omega]

theorem write (r : Data) (h : hit s m) :
    (read s (stamp i) r (m+1)).2=some (stamp (i+25*m)) := by
  rw [read,update,h.1,h.2]
  exact congrArg some (clock s i r m)

theorem retain (p : Phase) (r : Data) (h : ¬hit s m) :
    (read s p r (m+1)).2=(read s p r m).2 := by
  have q : (s (25*m) || s (25*m+1))=true := by
    unfold hit at h
    cases a : s (25*m) <;> cases b : s (25*m+1) <;> simp_all
  simp [read,update,q]

theorem fixed (p : Phase) (r : Data) (u : i≤j) (h : ∀ m≥i,¬hit s m) :
    (read s p r j).2=(read s p r i).2 := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]
    rw [retain p r (h j (by omega)),ih (by omega)]

theorem Silent.quiet (a : Silent x) (t : Nat) (p : Phase) (r : Data) (j : Nat) :
    (read (path x t) p r j).2=r :=
  fixed (i:=0) p r (by omega) (fun m _ => a.miss _ m)

/-- The shift d is the epoch of x. It can be nonzero for a rollout
starting after a physical intervention. No operational input beyond
the phase at departure and the sampled bits enters the readout. -/
theorem Wave.stable (w : Wave x L) (a : L≤t) (d : Nat) (r : Data) (u : t-L<j) :
    (read (path x t) (stamp (d+t)) r j).2=some (stamp (d+L)) := by
  have z := w.last a
  rw [fixed (i:=t-L+1) _ _ (by omega) (fun m y => z.2 m y),write _ z.1]
  have eq : stamp (d+t+25*(t-L))=stamp (d+L) := by
    apply Fin.ext; unfold stamp; simp only; omega
  rw [eq]

/-- A wakeup is a single high on the fixed four-cell test. The proof
allows any number of missed highs before the selected one. -/
def awake (x : Row) (t : Nat) := alarm (run x t)=true

theorem wake (a : Armed x (site n)) (cut : Nat) :
    (∃t,cut≤t ∧ awake x t) ↔ rings x := recurring a cut

theorem settle (a : Armed x (site n)) (e : first x (L+2)) (g : awake x t)
    (d : Nat) (r : Data) (u : t-L<j) :
    (read (path x t) (stamp (d+t)) r j).2=some (stamp (d+L)) := by
  have b := start a e
  have h : L+1≤t := Nat.le_of_not_gt fun q => Bool.false_ne_true ((b.2 _ q).symm.trans g)
  exact (wave a e).stable (by omega) d r u

/-- After any restart, just one wakeup suffices. The final overwrite
need not be identified by a separate end marker. -/
theorem restart (a : Armed x (site n)) (e : first x (L+2))
    (d cut : Nat) :
    ∃t,cut≤t ∧ awake x t ∧
      (if cut≤L+1 then t=L+1 else 2*(t-cut)≤cut-(L+1)+158) ∧
      ∀r j,t-L<j → (read (path x t) (stamp (d+t)) r j).2=some (stamp (d+L)) := by
  obtain ⟨t,b,h,z⟩ := bound a (start a e) cut
  exact ⟨t,b,h,z,fun r _ q => settle a e h d r q⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age

import Rule30.DoubleRelayBobbinTrackSoloFencePairDetection

/-! The two-sample receiver is installed on one row for an entire execution. A new pilot follows each receipt immediately. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable (s : Job)

def stage : Nat → Stage s
  | 0 => s.first
  | n+1 => next (stage n)

def index (n : Nat) := (stage s n).index
def receipt (n : Nat) := arrival (stage s n)
def tick (n : Nat) := fire (stage s n)
def hops (n : Nat) := steps (stage s n)

theorem reach (n : Nat) :
    (stage s n).beginAt+20≤receipt s n ∧ receipt s n+1=(stage s (n+1)).beginAt :=
  progress (stage s n)

theorem increases {n m : Nat} (l : n≤m) :
    (stage s n).beginAt≤(stage s m).beginAt ∧
    Keep (stage s n).x (stage s m).x (stage s n).beginAt := by
  induction m with
  | zero =>
    have a : n=0 := by omega
    subst n;exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  | succ m ih =>
    by_cases a : n=m+1
    · subst n;exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
    obtain ⟨h,g⟩ := ih (by omega)
    have q := reach s m
    exact ⟨by omega,g.join ((hold (stage s m)).small h)⟩

theorem later (n : Nat) : s.start+n≤(stage s n).beginAt := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := reach s n;omega

theorem bounds (n : Nat) :
    n≤index s n ∧ index s n≤s.rank (index s n) ∧
    s.payload.length≤s.rank (index s n) ∧ s.start+n+20≤receipt s n := by
  have a := later s n
  have b := reach s n
  have q := s.high (index s n)
  have v : index s n=(stage s n).beginAt+100+s.payload.length := rfl
  omega

def row : Row := fun i => (stage s ((11-i).toNat+1)).x i

theorem fixed (n : Nat) : Keep (stage s n).x (row s) (stage s n).beginAt := by
  intro i l
  rcases Nat.le_total n ((11-i).toNat+1) with a|a
  · exact (increases s a).2 i l
  have b := later s ((11-i).toNat+1)
  exact ((increases s a).2 i (by omega)).symm

theorem preserved : Keep s.east (row s) s.start := fixed s 0

theorem history (n : Nat) (t : Nat) (l : t<(stage s n).beginAt)
    (i : Int) (r : 11≤i) : run (stage s n).x t i=run (row s) t i :=
  light_cone (fun _ g _ => fixed s n _ (by omega))

theorem window (n : Nat) : Ready (stage s n) (row s) := by
  apply (ready (stage s n)).transport
  change Keep (stage s (n+1)).x (row s) (receipt s n+1)
  rw [(reach s n).2]
  exact fixed s _

theorem classified (n t : Nat)
    (l : (stage s n).beginAt≤t) (h : t<(stage s (n+1)).beginAt) :
    alarm (row s) t ↔ t+1=receipt s n ∧ heads s.source s.payload (s.rank (index s n))=true := by
  have b := (window s (n+1)).start
  rw [←(reach s n).2] at h b
  exact (window s n).classified l h b

theorem launched (n : Nat) :
    run (row s) (tick s n) (11+↑(hops s n))=heads s.source s.payload (s.rank (index s n)) :=
  (window s n).launched

theorem delivered (n : Nat) :
    run (row s) (receipt s n) 11=(!heads s.source s.payload (s.rank (index s n))) :=
  (window s n).output

theorem toggle (n : Nat) (b : Bool) :
    alarm (Wire.set (run (row s) (tick s n)) (11+↑(hops s n)) b) (hops s n-1) ↔ b=true :=
  (window s n).toggle b

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence

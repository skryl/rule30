import Rule30.DoubleRelayBobbinTrackSoloFenceStage

/-! One initial row realizes every stage with all earlier histories, western flights and launch edits preserved. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Job
variable (s : Job)

def stage : Nat → Stage s
  | 0 => s.first
  | n+1 => (stage n).next

def index (n : Nat) := (s.stage n).index
def receipt (n : Nat) := (s.stage n).receipt
def tick (n : Nat) := (s.stage n).tick
def hops (n : Nat) := (s.stage n).hops

theorem reach (n : Nat) :
    (s.stage n).beginAt+20≤s.receipt n ∧ s.receipt n+2=(s.stage (n+1)).beginAt :=
  (s.stage n).progress

theorem increases {n m : Nat} (l : n≤m) :
    (s.stage n).beginAt≤(s.stage m).beginAt ∧
    Keep (s.stage n).x (s.stage m).x (s.stage n).beginAt := by
  induction m with
  | zero =>
    have a : n=0 := by omega
    subst n;exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  | succ m ih =>
    by_cases a : n=m+1
    · subst n;exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
    obtain ⟨h,g⟩ := ih (by omega)
    have q := s.reach m
    exact ⟨by omega,g.join ((s.stage m).hold.small h)⟩

theorem later (n : Nat) : s.start+n≤(s.stage n).beginAt := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := s.reach n;omega

theorem bounds (n : Nat) :
    n≤s.index n ∧ s.index n≤s.rank (s.index n) ∧
    s.payload.length≤s.rank (s.index n) ∧ s.start+n+20≤s.receipt n := by
  have a := s.later n
  have b := s.reach n
  have q := s.high (s.index n)
  have v : s.index n=(s.stage n).beginAt+100+s.payload.length := rfl
  omega

def row : Row := fun i => (s.stage ((11-i).toNat+1)).x i

theorem fixed (n : Nat) : Keep (s.stage n).x s.row (s.stage n).beginAt := by
  intro i l
  rcases Nat.le_total n ((11-i).toNat+1) with a|a
  · exact (s.increases a).2 i l
  have b := s.later ((11-i).toNat+1)
  exact ((s.increases a).2 i (by omega)).symm

theorem preserved : Keep s.east s.row s.start := s.fixed 0

theorem history (n : Nat) (t : Nat) (l : t<(s.stage n).beginAt)
    (i : Int) (r : 11≤i) : run (s.stage n).x t i=run s.row t i :=
  light_cone (fun _ g _ => s.fixed n _ (by omega))

theorem window (n : Nat) : (s.stage n).Window s.row := by
  apply (s.stage n).ready.transport
  change Keep (s.stage (n+1)).x s.row (s.receipt n+2)
  rw [(s.reach n).2]
  exact s.fixed _

theorem classified (n t : Nat)
    (l : (s.stage n).beginAt≤t) (h : t<(s.stage (n+1)).beginAt) :
    alarm s.row t ↔ t+1=s.receipt n ∧ heads s.source s.payload (s.rank (s.index n))=true := by
  have b := (s.window (n+1)).start
  rw [←(s.reach n).2] at h b
  exact (s.window n).classified l h b

theorem launched (n : Nat) :
    run s.row (s.tick n) (11+↑(s.hops n))=heads s.source s.payload (s.rank (s.index n)) :=
  (s.window n).launched

theorem delivered (n : Nat) :
    run s.row (s.receipt n) 11=(!heads s.source s.payload (s.rank (s.index n))) :=
  (s.window n).output

theorem toggle (n : Nat) (b : Bool) :
    alarm (Wire.set (run s.row (s.tick n)) (11+↑(s.hops n)) b) (s.hops n-1) ↔ b=true :=
  (s.window n).toggle b

end Job

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence

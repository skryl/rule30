import Rule30.DoubleRelayBobbinTrackSoloFenceCallRead

/-! One initial row. The local announcement survives the entire remaining
installation. Even in a never-halting computation, visits continue forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (s : Job)

def stage : Nat → Stage s
  | 0 => s.first
  | n+1 => advance (stage n)

def visit (n : Nat) := date (stage s n)
def rank (n : Nat) := (stage s n).rank
def tick (n : Nat) := (stage s n).tick
def hops (n : Nat) := (stage s n).hops

theorem reach (n : Nat) : 2^(3*((stage s n).beginAt+100)) + 837*(stage s n).beginAt +
    75000 ≤ visit s n ∧ visit s n=(stage s (n+1)).beginAt :=
  ⟨progress _,rfl⟩

theorem growth (n : Nat) : (stage s n).beginAt+75000≤visit s n := by
  have u := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (reach s n).1
  omega

theorem later (n : Nat) : s.start+n≤(stage s n).beginAt := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [←(reach s n).2]
    have := growth s n
    omega

theorem increasing {n m : Nat} (l : n≤m) :
    (stage s n).beginAt≤(stage s m).beginAt ∧
      Keep (stage s n).x (stage s m).x (stage s n).beginAt := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | succ m ih =>
    by_cases e : n=m+1
    · subst n
      exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have := growth s m
    have g := (reach s m).2
    exact ⟨by omega,b.join ((keeps (stage s m)).small a)⟩

def row : Row := fun i => (stage s ((11-i).toNat+1)).x i

theorem preserved (n : Nat) : Keep (stage s n).x (row s) (stage s n).beginAt := by
  intro i l
  rcases Nat.le_total n ((11-i).toNat+1) with a|a
  · exact (increasing s a).2 i l
  have b := later s ((11-i).toNat+1)
  exact ((increasing s a).2 i (by omega)).symm

theorem window (n : Nat) : Fits (stage s n) (row s) :=
  (fits _).move (preserved s (n+1))

theorem covered {t : Nat} (a : s.start≤t) :
    ∃n,(stage s n).beginAt≤t ∧ t<visit s n := by
  induction t with
  | zero =>
    have e : (stage s 0).beginAt=s.start := rfl
    have := growth s 0
    exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases g : s.start≤t
    · obtain ⟨n,l,r⟩ := ih g
      by_cases d : t+1<visit s n
      · exact ⟨n,by omega,d⟩
      have v := growth s (n+1)
      have e := (reach s n).2
      exact ⟨n+1,by omega,by omega⟩
    have e : (stage s 0).beginAt=s.start := rfl
    have := growth s 0
    exact ⟨0,by omega,by omega⟩

theorem exact {t : Nat} (a : s.start≤t) :
    alarm (row s) t ↔ ∃ n, t+3=visit s n := by
  constructor
  · obtain ⟨n,l,r⟩ := covered s a
    exact fun g => ⟨n,((window s n).classified l r (window s (n+1)).start).mp g⟩
  rintro ⟨n,e⟩
  have b := growth s n
  exact ((window s n).classified (by omega) (show t<visit s n by omega)
    (window s (n+1)).start).mpr e

theorem next (n : Nat) : run (row s) (visit s n) 16=(!heads s.source s.payload (rank s n)) :=
  (window s n).output

theorem live {t : Nat} (a : s.start≤t) : read (row s) t ↔
    ∃n,t+3=visit s n ∧ heads s.source s.payload (rank s n)=true := by
  rw [read,exact s a]
  constructor
  · rintro ⟨⟨n,e⟩,h⟩
    rw [e,next] at h
    exact ⟨n,e,by simpa using h⟩
  rintro ⟨n,e,h⟩
  exact ⟨⟨n,e⟩,by rw [e,next,h];rfl⟩

theorem again (cut : Nat) : ∃ t≥cut, alarm (row s) t := by
  have a := growth s cut
  have b := later s cut
  exact ⟨visit s cut-3,by omega,(exact s (by omega)).mpr ⟨cut,by omega⟩⟩

theorem gaps (n : Nat) :
    2^(3*(visit s n+100)) + 837*visit s n + 75000 ≤ visit s (n+1) := (reach s (n+1)).1

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call

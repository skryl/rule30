import Rule30.DoubleRelayBobbinTrackSoloFenceKnockHear

/-! A stream of unboundedly separated visits on one row. All time indices are
for the proof. The nested two-word detector sees the station column only. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Pair (arrival steps fire tune)
variable {s : Job}

theorem gap (p : Stage s) :
    2^(3*(p.beginAt+100))+837*p.beginAt+75000≤arrival p := by
  let c := (tune p).clock
  have a : _≤fire p := (Reader.interval c s.live p.rank).1
  have g := Resume.gap_le c p.rank
  have d : (11:Int)-↑p.depth=c.tap (3*p.rank+1) := p.margin.2.trans (Pair.tap p).symm
  rw [Queue.Fast.Clock.tap,show c.d=38 from rfl] at d
  unfold Resume.gap at g
  have v := p.extent
  have j : 2^(3*(p.beginAt+100))≤Resume.group c p.rank :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(p.beginAt+100)≤3*p.rank))
      (Nat.le_mul_of_pos_left _ c.positive)
  have l := Pulse.depth p
  have := Pair.room p
  unfold Pair.arrival
  omega

variable (s : Job)
def stage : Nat → Stage s
  | 0 => s.first
  | n+1 => advance (stage n)

def visit (n : Nat) := arrival (stage s n)
def rank (n : Nat) := (stage s n).rank
def tick (n : Nat) := fire (stage s n)
def hops (n : Nat) := steps (stage s n)

theorem reach (n : Nat) : (stage s n).beginAt+20≤visit s n ∧
    visit s n+1=(stage s (n+1)).beginAt :=
  ⟨(Pair.progress _).1,rfl⟩

theorem gaps (n : Nat) : 2^(3*(visit s n+101))+837*(visit s n+1)+75000 ≤ visit s (n+1) :=
  gap (stage s (n+1))

theorem later (n : Nat) : s.start+n≤(stage s n).beginAt := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := reach s n;omega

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
    have := reach s m
    exact ⟨by omega,b.join ((hold (stage s m)).small a)⟩

def row : Row := fun i => (stage s ((11-i).toNat+1)).x i

theorem fixed (n : Nat) : Keep (stage s n).x (row s) (stage s n).beginAt := by
  intro i l
  rcases Nat.le_total n ((11-i).toNat+1) with a|a
  · exact (increasing s a).2 i l
  have b := later s ((11-i).toNat+1)
  exact ((increasing s a).2 i (by omega)).symm

theorem window (n : Nat) : Ready (stage s n) (row s) := fixed s (n+1)

theorem covered {t : Nat} (a : s.start≤t) :
    ∃n,(stage s n).beginAt≤t ∧ t≤visit s n := by
  induction t with
  | zero =>
    have e : (stage s 0).beginAt=s.start := rfl
    exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases g : s.start≤t
    · obtain ⟨n,l,r⟩ := ih g
      by_cases d : t+1≤visit s n
      · exact ⟨n,by omega,d⟩
      have v := reach s (n+1)
      have e := reach s n
      exact ⟨n+1,by omega,by omega⟩
    have e : (stage s 0).beginAt=s.start := rfl
    have := reach s 0
    exact ⟨0,by omega,by omega⟩

theorem exact {t : Nat} (a : s.start≤t+3) :
    bell (row s) t ↔ ∃ n,t+5=visit s n := by
  constructor
  · obtain ⟨n,l,r⟩ := covered s a
    exact fun b => ⟨n,((window s n).classify l r (window s (n+1)).start).mp b⟩
  rintro ⟨n,h⟩
  exact (window s n).last h

theorem data (n : Nat) : run (row s) (visit s n) 11=(!heads s.source s.payload (rank s n)) :=
  (window s n).output

theorem answer {t : Nat} (a : s.start≤t+3) : yes (row s) t ↔
    ∃ n,t+5=visit s n ∧ heads s.source s.payload (rank s n)=true := by
  rw [yes,exact s a]
  constructor
  · rintro ⟨⟨n,e⟩,h⟩
    rw [e,data] at h
    exact ⟨n,e,by simpa using h⟩
  rintro ⟨n,e,h⟩
  exact ⟨⟨n,e⟩,by rw [e,data,h];rfl⟩

theorem again (cut : Nat) : ∃ t≥cut, bell (row s) t := by
  have a := reach s cut
  have b := later s cut
  exact ⟨visit s cut-5,by omega,(exact s (by omega)).mpr ⟨cut,by omega⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock

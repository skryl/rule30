import Rule30.ForwardLoomRecallIssue

/-! A shared rail acts on the stored data after both the Seam
write sequence and a common high interval. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched.Control

def Detectable (u v : Word) (k r : Nat) := Probe.Split (awake u k) (awake v k) r
def rail (u v : Word) (k r : Nat) := Probe.west (awake u k) (awake v k) r
def delay (u v : Word) (k r : Nat) := Probe.stop r (Probe.extra (awake u k) (awake v k) r)
def cost (u v : Word) (k r : Nat) (w : Word) := release w k+delay u v k r+1
def setup (u v : Word) (k r : Nat) (w : Word) :=
  pre (frames w) (pre (wait k) (rail u v k r))
def code (u v : Word) (k r : Nat) :=
  Probe.install (setup u v k r) (cost u v k r) (fun _ => 106)
def runOn (u v : Word) (k r : Nat) (w : Word) :=
  fromTape w k (rail u v k r)

theorem installed (u v : Word) (k r : Nat) (w : Word) :
    (code u v k r).row w=runOn u v k r w := by
  apply Probe.encoded
  have h := fixed (fixed (Probe.fixed (awake u k) (awake v k) r) (wait k)) (frames w)
  rw [size,wait,List.length_replicate] at h
  rw [cost,release,delay,setup,rail]
  intro i l
  apply h i
  omega

variable {u v : Word} {k r n m : Nat} {q p : Bool}
  (a : Prefix u q n) (b : Prefix v p m) (g : Detectable u v k r)
include a b g

theorem compare :
    ¬doubleLow (runOn u v k r u) ∧
    firstGap (runOn u v k r v) (release v k+delay u v k r) := by
  exact ⟨(readyAt a k (rail u v k r)).quiet (Probe.Split.signal g).1,
    (readyAt b k (rail u v k r)).loud (Probe.Split.signal g).2.1⟩

omit g

theorem erased {s : Nat} (e : awake u k%2^s=awake v k%2^s) (z : Rail) :
    LeftOf (run (fromTape u k z) (release u k)) (run (fromTape v k z) (release v k)) s := by
  rw [(readyAt a _ _).eq,(readyAt b _ _).eq]
  intro i l
  by_cases t : i≤0
  · rw [build,build,if_pos t,if_pos t]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,right]
  exact ((Watched.Match.same e) j (by omega)).trans
    (Watched.initial _ _ j (by omega)).symm

end Rule30.ForwardLoom.Recall

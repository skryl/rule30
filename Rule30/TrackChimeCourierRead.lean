import Rule30.TrackChimeCourierJoin

/-! The first phase-26 sample is a transported one-site payload. Every
subsequent accepted observation is formed by the real rolling gate.
There is no restart or imposed edit at the end of a flight. -/
namespace Rule30.TrackChime.Courier.TrioStart
open TagRelay TagRelay.Apex
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1400000

def events (x : Row) (k : Nat) : Nat → Bool
  | 0 => payload x k
  | n+1 => Trio.choose (state x k (2*n)) (Trio.bit (tail x k) (2*n))
      (Trio.bit (tail x k) (2*n+1))

def fired (x : Row) (k : Nat) := Trio.locked (Trio.trace (events x k) 26)

variable {x : Row} {k m n : Nat}

theorem block (x : Row) (k n : Nat) :
    state x k (2*(n+1))=Trio.latch (Beat.kind (Trio.date 26 (n+1)))
      (state x k (2*n)) (events x k (n+1)) := by
  have z (j : Nat) (h : j<2) :
      Trio.mode 26 (2+(2*n+j))=Beat.kind (Trio.date 26 (n+1)) ∧
      Trio.focus 26 (2+(2*n+j))=Trio.pin (Beat.kind (Trio.date 26 (n+1))) j := by
    rw [show 2+(2*n+j)=2*(n+1)+j by omega]
    exact Trio.within _ _ _ h
  rw [Nat.mul_succ,state,state,events,(z 1 (by decide)).1,(z 1 (by decide)).2]
  have h := z 0 (by decide)
  rw [Nat.add_zero] at h
  rw [h.1,h.2]
  exact Trio.cycle _ _ _ _

theorem scan (x : Row) (k n : Nat) :
    state x k (2*n)=Trio.scan (events x k) 26 (n+1) := by
  induction n with
  | zero => rw [Nat.mul_zero,state,Trio.scan,Trio.scan,events];rfl
  | succ n ih => rw [block,Trio.scan,ih]

theorem holds (e : state x k m=3) (l : m≤n) : state x k n=3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  induction r with
  | zero => exact e
  | succ r ih => rw [←Nat.add_assoc,state,ih (by omega),Trio.closed]

theorem recognized (x : Row) (k : Nat) : (∃m,state x k m=3) ↔ fired x k := by
  rw [fired,←Trio.recognized]
  constructor
  · rintro ⟨m,p⟩
    exact ⟨m+1,(scan x k m).symm.trans (holds p (by omega))⟩
  rintro ⟨n,e⟩
  cases n with
  | zero => rw [Trio.scan] at e;contradiction
  | succ n => exact ⟨2*n,(scan x k n).trans e⟩

theorem watch (g : Launched x k) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense (tail x k) (1048576*m+u) ↔ state x k m=3 ∧ u=15163 := by
  have b := Trio.blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact Trio.detector (loaded g m) b _ l

theorem sensor (g : Launched x k) (dense : Bool) (t : Nat) :
    test count dense x (epoch k+t) ↔ ∃m,t=1048576*m+15163 ∧ state x k m=3 := by
  rw [Beacon.Long.shift]
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

end Rule30.TrackChime.Courier.TrioStart

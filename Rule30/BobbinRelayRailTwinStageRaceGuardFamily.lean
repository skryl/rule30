import Rule30.BobbinRelayRailTwinStageRaceGuardAlarm

/-!
Literal blocks for m increments and n decrements, then HOLD forever.
A raw high occurs exactly when m < n. Remembering a finite state after
the increment prefix cannot suffice for this language.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stable

def compare (m n : Nat) : Program := fun i =>
  if i<2*m then true else if i<2*(m+n) then false else i%2==0

theorem common (m n : Nat) :
    drop (input (compare m n)) (22+1816*(m+n))=drop (input (compare 0 0)) 22 := by
  rw [show 1816*(m+n)=908*(2*(m+n)) by omega,segmentAt,
    show drop (input (compare 0 0)) 22=Repeat.unscan (pulse.take 4) (stream (compare 0 0) 0)
      from segmentAt _ 0]
  apply congrArg
  funext i
  simp only [stream,compare]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show (2*(m+n)+i/908)%2=(0+i/908)%2 by omega]

theorem proper (m n : Nat) : regular (compare m n) := by
  intro j
  simp only [compare]
  (repeat' split) <;> simp <;> omega

theorem value (m n j : Nat) :
    count (compare m n) j=min m j-min n (j-m) := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count,ih]
    simp only [compare,show (2*j)%2=0 by omega,show (2*j+1)%2=1 by omega]
    (repeat' split) <;> simp [updated,Bool.toNat] <;> omega

theorem allowed (m n j : Nat) :
    valid (count (compare m n) j) (compare m n (2*j)) (compare m n (2*j+1)) ↔
      j<2*m ∨ m+n≤j := by
  rw [value]
  simp only [compare,show (2*j)%2=0 by omega,show (2*j+1)%2=1 by omega]
  (repeat' split) <;> simp [valid,Bool.toNat] <;> omega

theorem comparison (m n : Nat) :
    (∃j,visible (compare m n) j=true) ↔ m<n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro l
    have q := (infinite (proper m n)).mpr (fun j r _ => (allowed m n r).mpr (by omega))
    obtain ⟨r,z⟩ := h
    exact Bool.false_ne_true ((q r).symm.trans z)
  intro h
  exact ⟨2*m,((firstUnderflow (proper m n)).mpr
    ⟨fun r l => (allowed _ _ _).mpr (.inl l),fun g => by
      rw [allowed] at g;omega⟩).2⟩

theorem unbounded (k : Nat) (remember : Nat → Fin k) (finish : Fin k → Nat → Bool) :
    ¬∀m n,finish (remember m) n=true ↔ ∃j,visible (compare m n) j=true := by
  intro h
  obtain ⟨m,n,l,_,e⟩ := Cascade.duplicate k (fun i => (remember i).val) (fun i => (remember i).isLt)
  have q := (h m n).mpr ((comparison m n).mpr l)
  rw [show remember m=remember n from Fin.ext e] at q
  exact (Nat.lt_irrefl n) ((comparison n n).mp ((h n n).mp q))

end Stable
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard

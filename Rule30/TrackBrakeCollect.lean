import Rule30.TrackBrakeWords

/-! One readout for all snapshots. In spatial order, concatenate
nonempty raw records. A record is absent exactly when all its bits
are zero. No slot number, sweep number or phase is used in that test. -/
namespace Rule30.TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackKiln (X Y)
set_option Elab.async false

def fuse (f : Nat → Word) : Nat → Word
  | 0 => []
  | n+1 => fuse f n ++ f n

def trim (u : Word) := if u.contains true then u else []
def fragment (x : Row) (d t i : Nat) := trim (left x d i t) ++ trim (right x d i t)
def snapshot (x : Row) (d n t : Nat) := fuse (fragment x d t) n
def inlet (x : Row) (d n : Nat) := fuse (input x d) n

theorem peel (f : Nat → Word) (n : Nat)
    (h : ∀i,2*i+1<n → f (2*i+1)=[]) :
    fuse f n=fuse (fun i => f (2*i)) ((n+1)/2) := by
  have e (k : Nat) (l : 2*k≤n) : fuse f (2*k)=fuse (fun i => f (2*i)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,fuse,h k (by omega),List.append_nil,fuse,
        ih (by omega),fuse]
  by_cases q : n%2=0
  · rw [show (n+1)/2=n/2 by omega]
    simpa only [show 2*(n/2)=n by omega] using e (n/2) (by omega)
  have g := congrArg (fun z => z++f (2*(n/2))) (e (n/2) (by omega))
  change fuse f (2*(n/2)+1)=fuse (fun i => f (2*i)) (n/2+1) at g
  rwa [show 2*(n/2)+1=n by omega,show n/2+1=(n+1)/2 by omega] at g

theorem direct (f : Nat → Word) (g : Bool → Word) (w : Word)
    (e : ∀i a,w[i]?=some a → f i=g a) :
    fuse f w.length=w.flatMap g := by
  have z : fuse f w.length=(List.range w.length).flatMap f := by
    generalize w.length=n
    induction n with
    | zero => rfl
    | succ n ih => rw [fuse,ih,List.range_succ,List.flatMap_append];simp
  rw [z]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range]
  exact e i _ (List.getElem?_eq_getElem (by simpa using hj))

def thin (w : Word) : Nat → Word
  | 0 => w
  | k+1 => thin (Track.thin w) k

theorem collect (f : Nat → Word) (g : Bool → Word) (w : Word) (s k : Nat)
    (l : k≤s) (e : ∀i a,w[i]?=some a → f i=if k≤depth s i then g a else []) :
    fuse f w.length=(thin w k).flatMap g := by
  induction k generalizing f w s with
  | zero => exact direct _ _ _ (fun i a h => by simpa using e i a h)
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s =>
      have dead (i : Nat) (l : 2*i+1<w.length) : f (2*i+1)=[] := by
        rw [e _ _ (List.getElem?_eq_getElem l),depth,if_neg (by omega : ¬ (2*i+1)%2=0),if_neg (by omega)]
      rw [peel _ _ dead,←Track.thin_length,thin]
      apply ih _ _ s (by omega)
      intro i a h
      rw [Track.thin_at] at h
      rw [e _ _ h,depth,if_pos (by omega : 2*i%2=0),show 2*i/2=i by omega]
      simp only [Nat.succ_le_succ_iff]

theorem pieces (a : Bool) :
    trim (X a)=X a ∧ trim (Y a)=Y a ∧ trim (blank 8)=[] ∧ trim (blank 12)=[] := by
  decide +revert +kernel

theorem entry (d : Nat) (w : Word) :
    inlet (load d w) d w.length=Weave.input w := direct _ _ _ (fun _ _ => installed)

theorem even (d : Nat) (w : Word) (k : Nat) (h : k≤d+1) :
    snapshot (load d w) d w.length (clock (2*k))=Weave.input (thin w k) := by
  apply collect _ _ _ (d+1) k h
  intro i a e
  obtain ⟨u,v⟩ := both (d:=d) (k:=2*k) e (by omega)
  rw [fragment,u,v,show phase (2*k)=false by simp [phase],
    if_neg (by simp : ¬ (2*k≤2*depth (d+1) i+1 ∧ false=true)), (pieces a).2.2.2,List.append_nil]
  by_cases q : k≤depth (d+1) i
  · rw [if_pos ⟨by omega,rfl⟩,if_pos q,(pieces a).1];rfl
  rw [if_neg (by intro g;omega),if_neg q,(pieces a).2.2.1]

theorem odd (d : Nat) (w : Word) (k : Nat) (h : k≤d) :
    snapshot (load d w) d w.length (clock (2*k+1))=TrackKiln.ledger (thin w k) := by
  apply collect _ _ _ (d+1) k (by omega)
  intro i a e
  obtain ⟨u,v⟩ := both (d:=d) (k:=2*k+1) e (by omega)
  rw [fragment,u,v,show phase (2*k+1)=true by simp [phase],
    if_neg (by simp), (pieces a).2.2.1,List.nil_append]
  by_cases q : k≤depth (d+1) i
  · rw [if_pos ⟨by omega,rfl⟩,if_pos q,(pieces a).2.1]
  rw [if_neg (by intro g;omega),if_neg q,(pieces a).2.2.2]

end Rule30.TrackBrake

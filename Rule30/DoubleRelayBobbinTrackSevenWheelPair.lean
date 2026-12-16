import Rule30.DoubleRelayBobbinTrackSevenWheelRoute

/-! Recognize any ordered pair of residues, even equal ones. A mismatch can itself begin the next match. Checkpoint two is unused. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open Beat (latest hit low)

def pair (r s : Nat) : Program where
  next a v b :=
    if v=3 then 3 else if !b then v else
    if v=1 ∧ a.val=s then 3 else if a.val=r then 1 else 0
  closed := by intros;simp

def pairHits (r s : Nat) (f : Nat → Prop) :=
  ∃a b,adjacent f a b ∧ a%7=r ∧ b%7=s

def previous (r : Nat) (u : Nat → Bool) := latest u (fun n => date n%7=r)
def found (r s : Nat) (u : Nat → Bool) (n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ date i%7=s ∧ previous r u i
def Valid (r s : Nat) (u : Nat → Bool) (n : Nat) (v : State) :=
  (v=3 ↔ found r s u n) ∧ (v≠3 → (v=1 ↔ previous r u n))

variable {u : Nat → Bool} {n r s : Nat} {v : State}

theorem again (r s : Nat) (u : Nat → Bool) (n : Nat) :
    found r s u (n+1) ↔ found r s u n ∨ (u n=true ∧ date n%7=s ∧ previous r u n) := by
  constructor
  · rintro ⟨i,l,p⟩
    by_cases m : i=n
    · exact Or.inr (m ▸ p)
    exact Or.inl ⟨i,by omega,p⟩
  rintro (⟨i,l,p⟩|p)
  · exact ⟨i,by omega,p⟩
  exact ⟨n,by omega,p⟩

theorem quiet (g : Valid r s u n v) (e : u n=false) : Valid r s u (n+1) v := by
  unfold Valid
  rw [again,previous,low e]
  simpa only [e,Bool.false_eq_true,false_and,or_false] using g

theorem update (g : Valid r s u n v) (e : u n=true) :
    Valid r s u (n+1) ((pair r s).next (phase n) v true) := by
  unfold Valid
  rw [again,e,eq_self,true_and,←g.1]
  by_cases a : v=3
  · simp [a,pair]
  rw [←g.2 a,previous,hit e]
  by_cases t : v=1 ∧ date n%7=s
  · simp [pair,phase,a,t.1,t.2]
  have l : ¬(date n%7=s ∧ v=1) := fun q => t q.symm
  by_cases w : date n%7=r <;> simp [pair,phase,a,t,l,w,and_comm]

theorem pairCorrect (r s : Nat) (u : Nat → Bool) (n : Nat) :
    Valid r s u n (scan (pair r s) u n) := by
  induction n with
  | zero => simp [Valid,scan,found,previous,latest]
  | succ n ih =>
    rw [scan]
    cases e : u n with
    | true => exact update ih e
    | false =>
      have a (v : State) : (pair r s).next (phase n) v false=v := by
        by_cases z : v=3 <;> simp [pair,z]
      rw [a]
      exact quiet ih e

theorem mark (u : Nat → Bool) (i : Nat) : trace u (date i) ↔ u i=true := by
  constructor
  · rintro ⟨j,v,e⟩
    unfold date at e
    rwa [show i=j by omega]
  exact fun h => ⟨_,h,rfl⟩

theorem edge (u : Nat → Bool) (a b : Nat) :
    adjacent (trace u) (date a) (date b) ↔
    u a=true ∧ a<b ∧ u b=true ∧ ∀j,a<j → j<b → u j=false := by
  rw [adjacent,mark,mark]
  unfold date
  constructor
  · rintro ⟨p,l,q,r⟩
    refine ⟨p,by omega,q,?_⟩
    intro j v w
    cases e : u j with
    | false => rfl
    | true => exact False.elim (r (1048576*j) (by omega) (by omega) ⟨j,e,rfl⟩)
  rintro ⟨p,l,q,r⟩
  refine ⟨p,by omega,q,?_⟩
  rintro t v w ⟨j,e,g⟩
  unfold date at g
  rw [r j (by omega) (by omega)] at e
  contradiction

theorem pairRecognized (r s : Nat) (u : Nat → Bool) :
    (∃n,scan (pair r s) u n=3) ↔ pairHits r s (trace u) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨b,_,y,t,a,l,e,z,g⟩ := (pairCorrect _ _ _ _).1.mp h
    exact ⟨_,_,(edge ..).mpr ⟨e,l,y,g⟩,z,t⟩
  rintro ⟨i,j,h,a,b⟩
  obtain ⟨k,_,rfl⟩ := h.1
  obtain ⟨l,_,rfl⟩ := h.2.2.1
  obtain ⟨x,z,y,w⟩ := (edge ..).mp h
  exact ⟨l+1,(pairCorrect ..).1.mpr ⟨l,by omega,y,b,k,z,x,a,w⟩⟩

theorem pairTransport {p q : Nat → Prop} {f : Nat → Nat} (g : Routed p q f) :
    pairHits r s q ↔ pairHits r s p := by
  constructor
  · rintro ⟨i,j,e,x,y⟩
    obtain ⟨a,b,rfl⟩ := (g.exactly i).mp e.1
    obtain ⟨c,d,rfl⟩ := (g.exactly j).mp e.2.2.1
    exact ⟨a,c,(routedEdge g b d).mp e,(g.phase b).symm.trans x,(g.phase d).symm.trans y⟩
  rintro ⟨i,j,e,x,y⟩
  exact ⟨_,_,(routedEdge g e.1 e.2.2.1).mpr e,(g.phase e.1).trans x,(g.phase e.2.2.1).trans y⟩

theorem pairAlarm {x : Row} (g : Armed (pair r s) x) (dense : Bool) :
    (∃t,test count dense x t) ↔ pairHits r s (trace (data x)) :=
  (detected g (fun _ _ => rfl) _).trans (pairRecognized _ _ _)

theorem two {x : Row} {p : Nat → Prop} {f : Nat → Nat}
    (g : Armed (pair r s) x) (l : Link p f) (e : Supplies x (sent p f)) (dense : Bool) :
    ((∃t,test count dense x t) ↔ pairHits r s p) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ pairHits r s p) := by
  obtain ⟨u,a,h⟩ := receive l.grid e
  rw [detected g a,repeats g a,pairRecognized,h,pairTransport l.route]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Wheel

import Rule30.CompassBellApertureSevenAnchorClock

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan

def Timeline (s : Row) (L R D : Nat) (t : Nat → Nat) :=
  ∀ d<D, t d<t (d+1) ∧ ∃ x,
    Link s L d x ∧ table.Clear (begin s L R) (t d) (table.state 0 (frame L R d x)) ∧
    Scan.period (exponent L R d)*(Scan.period (exponent L R d)-2)+t d≤t (d+1)

variable {s : Row} {L R D : Nat} {t : Nat → Nat}

theorem timeline (h : Support s L R) (D : Nat) (q : ∀ i<D,¬alarm.fires (run s i)) :
    ∃ t x, Timeline s L R D t ∧ Link s L D x ∧
      table.Clear (begin s L R) (t D) (table.state 0 (frame L R D x)) := by
  induction D with
  | zero =>
    refine ⟨fun _ => 0,initialLine s L,fun _ h => by omega,⟨?_,?_⟩,?_⟩
    · intro i;rw [Nat.zero_add,initialLine,(Scan.read _ _).1];rfl
    · intro i;exact (Scan.read _ _).2
    rw [begin,input,←table.initial]
    exact .nil _
  | succ d ih =>
    obtain ⟨t,x,v,g,p⟩ := ih (fun i l => q i (by omega))
    obtain ⟨z,f,m,l,b,a⟩ := refresh h g (q d (by omega))
    let u (j : Nat) := if j=d+1 then t d+m else t j
    have e : u d=t d := if_neg (by omega)
    have r : u (d+1)=t d+m := if_pos rfl
    refine ⟨u,z,?_,f,by rw [r];exact p.add a⟩
    intro i o
    by_cases k : i=d
    · subst i
      rw [e,r]
      exact ⟨by omega,x,g,p,by omega⟩
    simpa only [u,if_neg (show i≠d+1 by omega),if_neg (show i+1≠d+1 by omega)] using v i (by omega)

theorem Timeline.mono (h : Timeline s L R D t) {i j : Nat} (l : i≤j) (p : j≤D) :
    t i≤t j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h j (by omega)).1)

def index (L R : Nat) (t : Nat → Nat) (d j : Nat) (b : Bool) :=
  t d+ScanHead.relative (exponent L R d) d (d+L+1+j) (binary b false)

theorem Timeline.read (h : Timeline s L R D t) {d : Nat} (p : 16≤d) (q : d<D)
    (j : Nat) (l : 0<j) (u : d+L+1+j<width L R d) :
    let b := run s d (1+↑j)
    let k := index L R t d j b
    t d≤k ∧ k<t (d+1) ∧ (input s L R).length≤k ∧
      Fires d (binary b false) (iterateSource CTS.next (begin s L R) k) := by
  obtain ⟨_,x,g,a,r⟩ := h d q
  have e : x (d+L+1+j)=binary (run s d (1+↑j)) false := by
    have v : x (d+L+1+j)=binary (bit (x (d+L+1+j))) (tag (x (d+L+1+j))) :=
      (show ∀ y : Digit,y=binary (bit y) (tag y) by decide) _
    rw [g.marks,label,decide_eq_false (by omega : ¬(d+L+1+j=d ∨ d+L+1+j=d+L ∨ d+L+1+j=d+L+1)),
      show d+L+1+j=d+(L+1+j) by omega,g.data,
      show (↑(L+1+j:Nat)-↑L:Int)=1+↑j by omega] at v
    rwa [show d+(L+1+j)=d+L+1+j by omega] at v
  obtain ⟨w,b⟩ := activeAt x u
  have v := fitsInside L R d x p
  have f := (large s L R d p).2
  unfold Scan.period at f
  dsimp only
  rw [index,←e,a.arrive]
  refine ⟨Nat.le_add_right _ _,by omega,?_,b⟩
  unfold ScanHead.relative;omega

end Rule30.Watched.Control.Seven.Edge.Anchor

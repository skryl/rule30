import Rule30.CompassBellApertureSevenCircuitAddress

/-!
All source commands below belong to one schedule. Each lies strictly
before the next frame begins. All commands of interest occur after the
last bit of the supplied tape has been consumed.
-/
namespace Rule30.Watched.Control.Seven.Edge.ScanHead
open Scan

def whenAt (w : List Bool) (t : Nat → Nat) (d i : Nat) (b : Bool) :=
  t d+relative (scale w d) d (d+i) (binary b false)

def Inside (w : List Bool) (t : Nat → Nat) (d i : Nat) (b : Bool) :=
  let j := whenAt w t d i b
  t d≤j ∧ j<t (d+1) ∧ (tape w).length≤j ∧
    Active d (binary b false) (iterateSource CTS.next (start w) j) ∧
    ∀ u<j, ¬reader.Mark (iterateSource CTS.next (start w) u)

def Schedule (w : List Bool) (D : Nat) (t : Nat → Nat) :=
  ∀ d<D,t d<t (d+1) ∧
    (16≤d → ∀ i,0<i → d+i<extent w d → Inside w t d i (run (Edge.seed w) d (1+↑i)))

theorem Schedule.mono {w D t} (h : Schedule w D t) {i j : Nat}
    (l : i≤j) (p : j≤D) : t i≤t j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h j (by omega)).1)

theorem ordered {w D t} (h : Schedule w D t) {d e i j : Nat} {a b : Bool}
    (u : Inside w t d i a) (v : Inside w t e j b) (p : d<e) (q : e<D) :
    whenAt w t d i a<whenAt w t e j b :=
  Nat.lt_of_lt_of_le u.2.1 (Nat.le_trans (h.mono p (by omega)) v.1)

theorem place {w : List Bool} {d n m : Nat} {s : Line} {z : CTS.Config reader.program}
    {t : Nat → Nat} (x : n=t d) (y : n+m=t (d+1))
    (g : MatchLine d (run (Edge.seed w) d) s)
    (h : reader.Clear (start w) n (reader.state 0 (frame w d s)))
    (b : Scan.period (scale w d)*(Scan.period (scale w d)-2)≤m)
    (a : reader.Clear (reader.state 0 (frame w d s)) m z)
    (p : 16≤d) (i : Nat) (l : 0<i) (u : d+i<extent w d) :
    Inside w t d i (run (Edge.seed w) d (1+↑i)) := by
  have v : s (d+i)=binary (run (Edge.seed w) d (1+↑i)) false := by
    have e : s (d+i)=binary (bit (s (d+i))) (tag (s (d+i))) :=
      (show ∀ x : Digit,x=binary (bit x) (tag x) by decide) _
    rw [g.data,g.marks,decide_eq_false (by omega : ¬d+i=d)] at e
    exact e
  obtain ⟨k,q⟩ := activeAt s u
  have small := Nat.lt_of_lt_of_le k (Nat.le_trans (fitsInside w d s p) b)
  have prior : (tape w).length≤relative (scale w d) d (d+i) (s (d+i)) := by
    have e := (large w d p).2
    unfold Scan.period at e
    unfold relative;omega
  rw [Inside,whenAt,←v,←x,←y]
  refine ⟨Nat.le_add_right _ _,Nat.add_lt_add_left small _,by omega,?_,?_⟩
  · rw [h.arrive];exact q
  intro j r
  exact (h.add a).avoid (by omega)

theorem refresh {w : List Bool} {d : Nat} {s : Line}
    (g : MatchLine d (run (Edge.seed w) d) s)
    (h : ∀ i<d+1,requested w i=false) :
    ∃ z, MatchLine (d+1) (run (Edge.seed w) (d+1)) z ∧
      ∃ m, 0<m ∧ Scan.period (scale w d)*(Scan.period (scale w d)-2)≤m ∧
        reader.Clear (reader.state 0 (frame w d s)) m (reader.state 0 (frame w (d+1) z)) := by
  have a := g.shift (quiet w d (fun i l => h i (by omega)))
  have b (i : Nat) (_ : i<extent w d) : Scan.probe model (Edge.phase d) s i=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact Bool.false_ne_true ((h d (by omega)).symm.trans ((g.test _).mp e).2)
  have c := scans (enough w d) (Edge.phase d) s
  rw [notMarked model b _ _ (MatchLine.tail (d:=d) (w:=w) a),←Scan.twice] at c
  obtain ⟨n,v,y⟩ := c
  obtain ⟨j,p,q⟩ := progress model (again model (Scan.period (scale w d+1))
    (extent w d+model.extra) (Edge.phase d+1) Scan.clock
    (produce (Edge.phase d) s) (produce (Edge.phase d) s) (lastPhase (scale w d) (extent w d) s))
    (by simp [third];omega)
  refine ⟨_,a,n+j,by omega,by omega,?_⟩
  rw [frame,frame,Edge.later,grows]
  exact y.add q

theorem schedule (w : List Bool) (D : Nat) (q : ∀ i<D,requested w i=false) :
    ∃ t s, Schedule w D t ∧ MatchLine D (run (Edge.seed w) D) s ∧
      reader.Clear (start w) (t D) (reader.state 0 (frame w D s)) := by
  induction D with
  | zero =>
    refine ⟨fun _ => 0,base w,fun _ h => by omega,⟨?_,?_⟩,?_⟩
    · intro i;rw [Nat.zero_add,base,(Scan.read _ _).1];rfl
    · intro i;exact (Scan.read _ _).2
    rw [start,tape,←reader.initial]
    exact .nil _
  | succ d ih =>
    obtain ⟨t,s,v,g,h⟩ := ih (fun i l => q i (by omega))
    obtain ⟨z,f,m,p,b,a⟩ := refresh g q
    let u (j : Nat) := if j=d+1 then t d+m else t j
    have e : u d=t d := if_neg (by omega)
    have r : u (d+1)=t d+m := if_pos rfl
    refine ⟨u,z,?_,f,by rw [r];exact h.add a⟩
    intro i l
    by_cases k : i=d
    · subst i
      exact ⟨by omega,place e.symm r.symm g h b a⟩
    have j := v i (by omega)
    simpa only [Inside,whenAt,u,if_neg (show i≠d+1 by omega),
      if_neg (show i+1≠d+1 by omega)] using j

end Rule30.Watched.Control.Seven.Edge.ScanHead

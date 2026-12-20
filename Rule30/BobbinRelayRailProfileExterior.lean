import Rule30.BobbinRelayRailProfilePhysical

/-!
The infinite storage orbit has one common periodic exterior. For a
chosen finite release, the extra twelve scan layers amount to a fixed
144-site phase shift of that same exterior. Changes of the release
date, input bit or finite continuation affect only a finite patch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
open RingScan Carry Shadow.Control
set_option Elab.async false

def Matches (x y : Tape) (d m : Nat) := ∀ i,m≤i → x i=y (d+i)

variable {x y : Tape} {d m : Nat}

theorem Matches.fillBoth (h : Matches x y d m) (q : Carry) :
    Matches (fill q x) (fill q y) d (m+2) := by
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
  rw [Nat.add_comm 2 j,←Nat.add_assoc,fill,fill,push,push,
    h _ (by omega),h _ (by omega),h _ (by omega),Nat.add_assoc,Nat.add_assoc d j 1]

theorem Matches.pack (h : Matches x y d m) : Matches (packed false x) (packed false y) d (m+42) := by
  intro i hi
  have e := ((h.fillBoth cold).fillBoth warm).fillBoth hot
  rw [packed,packed,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),
    show d+i-36=d+(i-36) by omega]
  exact e _ (by omega)

theorem Matches.run (h : Matches x y d m) (k : Nat) :
    Matches (blank k x) (blank k y) d (m+42*k) := by
  induction k with
  | zero => simpa [blank] using h
  | succ k ih => rw [show m+42*(k+1)=m+42*k+42 by omega];exact ih.pack

theorem residual (x : Tape) : drop (scan (packed false x)) 36=fill warm (fill cold x) := by
  have h : state (packed false x) 36=hot := by
    have a : state (mask false) 36=hot := by decide +kernel
    exact (before (y:=mask false) (fun _ l => if_pos l)).trans a
  rw [handover,h,packed,Rec.tail]
  exact unpack hot _

theorem residue (x : Tape) (i : Nat) (l : 4≤i) :
    scan (packed false x) (36+i)=steps x 2 i := by
  have e := congrFun (residual x) i
  exact e.trans (fillWindow (n:=2) l (fun _ r =>
    fillWindow (n:=0) r (fun _ _ => rfl) cold) warm)

theorem periodic : ∃ b p,0<p ∧ b+p≤61+2^42 ∧ ∀ y, Repeats (entry y constant) b p := by
  obtain ⟨b,p,hp,l,r⟩ := Rail.periodic (f:=fun _ => false) (j:=0) (k:=1)
    (by decide) (fun _ => rfl)
  refine ⟨61+b,p,hp,by omega,?_⟩
  intro y i hi
  have a (j : Nat) (hj : 61≤j) : entry y constant j=steps constant 2 (j-57) := by
    rw [entry,Rec.concat,if_neg (by omega),show j-21=36+(j-57) by omega]
    exact (congrArg (fun s => scan s (36+(j-57))) (extend 1)).trans
      (residue constant _ (by omega))
  rw [a _ (by omega),a _ (by omega),show i+p-57=i-57+p by omega]
  exact Rec.window _ _ _ _ (by omega) (fun _ _ _ => r _ (by omega))

theorem fillMany (t : Trace) (h : ∀ i,m≤i → x i=y i) (i : Nat) (l : m+2*t.length≤i) :
    fillTrace t x i=steps y t.length i := by
  induction t generalizing i with
  | nil => exact h _ (by simpa using l)
  | cons q t ih =>
    rw [List.length_cons] at l ⊢
    exact fillWindow (n:=m+2*t.length) (by omega) ih q

theorem supplied {f : Program} {k : Nat} (h : ∀ j≥k,f j=false) :
    Matches (supply f) constant 144 (42*k+24) := by
  intro i hi
  have a : stock (fun _ => false) (0+4)=constant :=
    Rail.equal (fun _ => rfl)
  have b := travel (fun _ => false) 0 4 i (by omega)
  rw [a] at b
  exact (fillMany (x:=stock f 0) (y:=constant) (m:=42*k) waiting
    (finitePatch h) i hi).trans b.symm

theorem patch (n : Nat) (y z : Bool) {f : Program} {k : Nat} (h : ∀ j≥k,f j=false) :
    Matches (entry y (prepare n f)) (entry z constant) 144 (42*(k+count n)+43) := by
  intro i hi
  have e := (((supplied h).run (count n-1)).fillBoth cold).fillBoth warm
  have c : 1≤count n := by unfold count;omega
  have a : constant=packed false (blank (count n-1) constant) := by
    exact extend (count n-1+1)
  have b : prepare n f=packed false (blank (count n-1) (supply f)) := by
    exact congrArg (fun j => blank j (supply f)) (show count n=count n-1+1 by omega)
  have r := congrFun (residual (blank (count n-1) (supply f))) (i-57)
  have t := congrFun (residual (blank (count n-1) constant)) (144+(i-57))
  rw [entry,entry,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),a,b,
    show i-21=36+(i-57) by omega,show 144+i-21=36+(144+(i-57)) by omega]
  exact r.trans ((e _ (by omega)).trans t.symm)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed

import Rule30.DoubleLiveCycleBranch

/-!
The odd-mass continuation needs only one writable direction ray.
The other live data are the distance to the next pair and the
zero flag. Both legs can now start on consecutive launches.
-/
namespace Rule30.Two.LiveCycle.Relay
open Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add same front)
open HeadContact (single)

def tap (n : Nat) := (layout n).ray 0
def period (n : Nat) := (layout n).period 0
def first (n : Nat) := (layout n).start 0
def last (n : Nat) := (layout n).finish 0
def gap (n : Nat) := period n+first n-last n
def level (n : Nat) := (layout n).d.tape.i

theorem bounds (n : Nat) :
    0<first n ∧ first n≤last n ∧ last n<period n ∧ last n=first n+2*n :=
  ⟨((layout n).bounds 0).1,((layout n).bounds 0).2.1,((layout n).bounds 0).2.2,
    (layout n).size 0⟩

structure Arm (n : Nat) (o : Bool) (s : Nat) (x : Row) : Prop where
  lo : first n≤s
  hi : s≤last n
  dir : x (tap n)=o
  high : ∀ i>tap n, x i=frame single.seed s i

variable {n j s : Nat} {o : Bool} {x y : Row}

private theorem reference (g : Stop.Valid (layout n) 0 (.move j o s)) :
    Arm n o s (Stop.row (layout n) 0 (.move j o s)) := by
  refine ⟨g.1,g.2.1,(Stop.gate _ _ g).2.1,?_⟩
  intro i h
  rw [Stop.row,Stop.time,add]
  have a : single.Armed (level n) (frame single.seed (period n*Stop.launch 0 j o)) := by
    have e := single.armed (level n) (Stop.launch 0 j o)
    rw [HeadContact.Train.phase,← Nat.mul_assoc] at e
    exact e
  exact same (a:=tap n+1) (fun k l => a k (by change tap n<k;omega)) _ i (by omega)

theorem of_ring {r : Int} (h : Ring n (.move j o s) x r) : Arm n o s (view x r) := by
  have g := reference h.valid
  have l : (layout n).aux 0<tap n := (layout n).d.tape.decreasing (Nat.lt_succ_self _)
  exact ⟨g.lo,g.hi,(h.matchAt _ (by omega)).trans g.dir,fun i u =>
    (h.matchAt i (by omega)).trans (g.high i u)⟩

theorem Arm.valid (h : Arm n o s x) : Stop.Valid (layout n) 0 (.move 0 o s) :=
  ⟨h.lo,h.hi,fun z => by contradiction⟩

theorem Arm.live (h : Arm n o s x) : Stop.Live (layout n) x o s := by
  apply (Stop.gate _ _ h.valid).transfer
  have g := reference h.valid
  intro k l
  change tap n≤k at l
  rcases show tap n=k ∨ tap n<k by omega with e|u
  · rw [←e];exact h.dir.trans g.dir.symm
  exact (h.high k u).trans (g.high k u).symm

theorem Arm.write (h : Arm n o s x) :
    x (tap n+2)=decide (s=last n) ∧
      frame x 1 (tap n)=(o ^^ decide (s=last n)) := by
  have g := h.live
  rw [← show x (tap n+2)=decide (s=last n) from g.2.2.1]
  exact ⟨rfl,g.2.2.2⟩

theorem Arm.move (h : Arm n o s x) (l : s<last n) :
    Arm n o (s+1) (frame x 1) := by
  refine ⟨Nat.le_succ_of_le h.lo,l,by rw [h.write.2,decide_eq_false (by omega),Bool.xor_false],?_⟩
  intro k a
  rw [add]
  exact same (a:=tap n+1) (fun i g => h.high i (by omega)) _ _ (by omega)

private theorem seed_low (n s : Nat) (a : s≤last n) : frame single.seed s (tap n)=false := by
  have e : tap n<(single.site:Int)-2*↑(last n) :=
    (Stop.gate _ _ (show Stop.Valid (layout n) 0 (.move 0 true (last n)) from
      ⟨(bounds n).2.1,Nat.le_refl _,fun g => by contradiction⟩)).1.order
  exact (single.start.after s).2 _ (by omega)

theorem Arm.turn (h : Arm n o (last n) x) :
    Arm n (!o) (first n) (frame x (gap n)) := by
  let r := tap n
  let a := frame single.seed (last n)
  let b := frame single.seed (first n)
  have f := bounds n
  have c : single.Armed (level n) single.seed := fun _ _ => rfl
  have d : Rightmost (frame single.seed (period n)) single.seed r :=
    ⟨by rw [show frame single.seed (period n) r=(!single.seed r) from c.toggle]
        cases single.seed r <;> decide,c.back⟩
  have e : Rightmost (frame a (gap n)) b r := by
    unfold a b
    rw [←add,show last n+gap n=period n+first n by unfold gap;omega,add]
    exact front d _
  have lo : a r=false := seed_low n _ (Nat.le_refl _)
  have hi : b r=false := seed_low n _ f.2.1
  have up : ∀ k>r, x k=a k := h.high
  refine ⟨Nat.le_refl _,f.2.1,?_,fun k l => (same (a:=r+1)
    (fun i u => up i (by omega)) _ k (by change r<k at l;omega)).trans (e.2 k l)⟩
  have one : frame a (gap n) r=true := by
    have p := e.1
    rw [hi] at p
    cases t : frame a (gap n) r <;> simp_all only [t,ne_eq,not_true_eq_false]
  change frame x (gap n) r=_
  cases u : o
  · have g : ∀ k≥r, x k=a k := by
      intro k l
      rcases show r=k ∨ r<k by omega with v|v
      · rw [←v,lo];exact h.dir.trans u
      exact up k v
    exact (same g _ _ (Int.le_refl _)).trans one
  have z : Rightmost x a r := ⟨by rw [lo,show x r=true from h.dir.trans u];decide,up⟩
  have p := (front z (gap n)).1
  rw [one] at p
  exact Bool.eq_false_iff.mpr p

theorem Arm.shift (h : Arm n o s x) (k : Nat) (g : s+k≤last n) :
    Arm n o (s+k) (frame x k) := by
  induction k with
  | zero => simpa only [Nat.add_zero,Ruler.origin] using h
  | succ k ih =>
    rw [Nat.add_succ,add]
    exact (ih (by omega)).move (by omega)

theorem Arm.half (h : Arm n o (first n) x) :
    Arm n (!o) (first n) (frame x (period n)) := by
  have b := bounds n
  have a := h.shift (2*n) (by omega)
  rw [← b.2.2.2] at a
  have e := a.turn
  rw [←add,show 2*n+gap n=period n by unfold gap;omega] at e
  exact e

theorem Arm.repeat (h : Arm n o (first n) x) (k : Nat) :
    Arm n o (first n) (frame x (period n*(2*k))) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Ruler.origin] using h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two,add,add]
    simpa only [Bool.not_not] using ih.half.half

end Rule30.Two.LiveCycle.Relay

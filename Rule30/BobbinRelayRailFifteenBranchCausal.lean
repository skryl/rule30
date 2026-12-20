import Rule30.BobbinRelayRailFifteenBranchRun

/-!
The generated zero wire and its causal role. On the untouched orbit
it is high exactly at zero. In a diagnostic copy we replace just that
one cell at the specified date. The later ordinary period-15 nonzero
bit then follows the selected five-state computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000

inductive ContactOrder : Order → (Bool → Bool) → Prop where
  | feedback (b : Bool) : ContactOrder (.feedback b) (fun v => v && !b)
  | rail (w : Rail.Word) : ContactOrder (.rail w) (Dispatch.result w)

def trial (f : Script) (j : Nat) (v : Bool) :=
  Rec.trial (row (seed f)) (tick f j) (wire f j 13) v

variable {f : Script} {j : Nat} {g : Bool → Bool} {o : Order}

theorem report {x s : Tape} {n i : Nat} (k : ContactOrder o g)
    (h : Loaded x n i (o.code.encode s)) :
    passes x 3 (n+13)=(i == 0) := by
  cases k with
  | feedback b => exact Dispatch.contact (s:=packed b (Dispatch.output s)) h
  | rail w => exact Dispatch.contact (s:=(Dispatch.roll w).encode s) h

theorem change {x s : Tape} {n i : Nat} (k : ContactOrder o g)
    (h : Loaded x n i (o.code.encode s)) (v : Bool) :
    Loaded (passes (replace (passes x 3) (n+13) v) (o.code.depth-3))
      (n+o.code.width) (g v).toNat s := by
  cases k with
  | feedback b => exact Dispatch.override (b:=b) h v
  | rail w =>
    have e : (Order.rail w).code.depth-3=7+3*w.length := by
      rw [Order.code,(Dispatch.cost w).2]; omega
    rw [e]
    exact Dispatch.forceWord (w:=w) h v

theorem input (h : valid f j) (k : ContactOrder (f j) g) :
    run (row (seed f)) (tick f j) (wire f j 13)=(value f j == 0) := by
  rw [signals _ _ _ (by decide)]
  exact report k (prepared h)

theorem operand {b : Bool} (h : valid f j) (e : f j=.feedback b) :
    run (row (seed f)) (tick f j) (wire f j 18)=b := by
  rw [signals _ _ _ (by decide)]
  have t := prepared h
  rw [e] at t
  exact (Dispatch.controls (b:=b) (s:=feed f (j+1)) t).2

theorem only (h : valid f j) (k : ContactOrder (f j) g) (v : Bool) (i : Int) :
    trial f j v i≠run (row (seed f)) (tick f j) i ↔
      i=wire f j 13 ∧ v≠(value f j == 0) := by
  by_cases l : i=wire f j 13
  · subst i;simp [trial,Rec.trial,input h k]
  simp [trial,Rec.trial,l]

theorem force (h : valid f j) (k : ContactOrder (f j) g) (v : Bool) :
    run (trial f j v) (time f (j+1) 0-tick f j) (site f (j+1) 0)=g v := by
  obtain ⟨w,d⟩ := move f j
  have z := (change k (prepared h) v).value
  rw [←w,show cut f (j+1)=cut f (j+1)-1+1 by unfold cut;omega] at z
  have r := Fifteen.test z
  rw [←passes_add,←passes_add] at r
  have a : ((g v).toNat != 0)=g v := by cases g v <;> rfl
  rw [a] at r
  have c := (f j).cost
  have p (i : Nat) (hi : i<bound f j) :
      Rec.edited (seed f) (cut f j+13) (tick f j) v i=
        replace (passes (seed f) (depth f 0 j+3)) (cut f j+13) v i := by
    rw [Rec.edited,tick,replace,replace,observe _ _ _ _ (by unfold bound;omega) hi]
  have l : cut f (j+1)-1<bound f j := by unfold bound;omega
  have t := Rec.elapsed (Rec.edited (seed f) (cut f j+13) (tick f j) v)
    (bound f j) (bound f (j+1)) (depth f 0 j+3) ((f j).code.depth-3+1) (cut f (j+1)-1)
    (by unfold bound;omega) (grows f j) l
  rw [show depth f 0 j+3+((f j).code.depth-3+1)=depth f 0 (j+1)+1 by omega] at t
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt t.1)).symm.trans
    (t.2.trans ((Rec.equalPasses p _ _ l).trans r))

theorem result (h : valid f j) (k : ContactOrder (f j) g) :
    run (row (seed f)) (time f (j+1) 0) (site f (j+1) 0)=g (value f j == 0) := by
  have t : trial f j (value f j == 0)=run (row (seed f)) (tick f j) := by
    funext i
    exact Classical.byContradiction (fun q => ((only h k _ i).mp q).2 rfl)
  have e := force h k (value f j == 0)
  rw [t,←run_add, Nat.add_sub_of_le] at e
  · exact e
  have u := move f j
  have c := (f j).cost
  have p := (Rec.elapsed dark (bound f j) (bound f (j+1)) (depth f 0 j+3)
    ((f j).code.depth-3+1) 0 (by unfold bound;omega) (grows f j) (by unfold bound;omega)).1
  rw [show depth f 0 j+3+((f j).code.depth-3+1)=depth f 0 (j+1)+1 by omega] at p
  exact Nat.le_of_lt p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed

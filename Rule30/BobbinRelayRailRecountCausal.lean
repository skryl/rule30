import Rule30.BobbinRelayRailRecountRun

/-!
A raw positivity bit and a raw operand govern the following count.
Replacing either one, in separate diagnostic copies, changes the next
ordinary zero test according to the same truth table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
open RingScan Carry Shadow.Control
set_option Elab.async false

private theorem operand {x s : Tape} {n : Nat} {p b : Bool}
    (h : Contact.Ready x n (label p) (packed b s)) (v : Bool) :
    Contact.Ready (replace x (n+2) v) n (label p) (packed v s) := by
  constructor
  · have e : ∀ i<n,replace x (n+2) v i=x i := fun _ l => if_neg (by omega)
    have a := (Profile.launch e 3).trans (Profile.launch (x:=x) (n:=n) (fun _ _ => rfl) 3).symm
    rw [triple,triple] at a
    exact (injective a).trans h.active
  funext i
  rw [drop,replace,show x (n+i)=_ from congrFun h.tail i]
  by_cases l : i<36
  · rw [packed,packed,Rec.concat,Rec.concat,if_pos l,if_pos l]
    by_cases r : i=2
    · subst i;rw [if_pos rfl,Rail.literal]
    rw [if_neg (by omega),outside _ _ _ l r]
  rw [if_neg (by omega),packed,packed,Rec.concat,Rec.concat,if_neg l,if_neg l]

def offset (fresh : Bool) := if fresh then 17 else 4
def changed (p b fresh v : Bool) := if fresh then nor p v else nor v b

theorem overwrite {x s : Tape} {n k : Nat} {b : Bool} (h : Ready x n k (gate b s))
    (fresh v : Bool) :
    Ready (passes (replace (passes x 8) (n+offset fresh) v) 3) (n+85)
      (changed (positive k) b fresh v) s := by
  cases fresh
  · exact override h v
  exact write (n:=n+15) (operand (ordinary h) v)

variable {f : Script} {j : Nat} {b : Bool}

theorem feedback (h : valid f j) (e : f j=.feedback b) :
    Ready (passes (seed f) (depth f 0 j)) (cut f j) (value f j) (gate b (feed f (j+1))) := by
  have a := prepared h
  rw [e] at a
  exact a

theorem input (h : valid f j) (e : f j=.feedback b) :
    run (row (seed f)) (time f j 0) (wire f j 4)=positive (value f j) ∧
    run (row (seed f)) (time f j 0) (wire f j 17)=b := by
  rw [signals _ _ _ (by decide),signals _ _ _ (by decide)]
  exact controls (feedback h e)

def trial (f : Script) (j : Nat) (fresh v : Bool) :=
  Rec.trial (row (seed f)) (time f j 0) (wire f j (offset fresh)) v

theorem only (h : valid f j) (e : f j=.feedback b) (fresh v : Bool) (i : Int) :
    trial f j fresh v i≠run (row (seed f)) (time f j 0) i ↔
      i=wire f j (offset fresh) ∧ v≠(if fresh then b else positive (value f j)) := by
  by_cases l : i=wire f j (offset fresh)
  · subst i;cases fresh <;> simp [trial,Rec.trial,offset,(input h e).1,(input h e).2]
  simp [trial,Rec.trial,l]

theorem force (h : valid f j) (e : f j=.feedback b) (fresh v : Bool) :
    run (trial f j fresh v) (time f (j+1) 0-time f j 0) (site f (j+1) 0)=
      (changed (positive (value f j)) b fresh v==0) := by
  have a := overwrite (feedback h e) fresh v
  obtain ⟨w,d⟩ := move f j
  rw [e] at w d
  change cut f (j+1)=cut f j+85 at w
  change depth f 0 (j+1)=depth f 0 j+11 at d
  have z := a.profile
  rw [show cut f j+85=cut f (j+1)-1+1 by omega] at z
  have r := z.test
  rw [←passes_add,←passes_add] at r
  have p (i : Nat) (hi : i<bound f j) :
      Rec.edited (seed f) (cut f j+offset fresh) (time f j 0) v i=
        replace (passes (seed f) (depth f 0 j+8)) (cut f j+offset fresh) v i := by
    rw [Rec.edited,time,replace,replace,observe _ _ _ _ (by unfold bound;omega) hi]
  have l : cut f (j+1)-1<bound f j := by unfold bound;omega
  have t := Rec.elapsed (Rec.edited (seed f) (cut f j+offset fresh) (time f j 0) v)
    (bound f j) (bound f (j+1)) (depth f 0 j+8) (3+8) (cut f (j+1)-1)
    (by unfold bound;omega) (by unfold bound;omega) l
  rw [show depth f 0 j+8+(3+8)=depth f 0 (j+1)+8 by omega] at t
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt t.1)).symm.trans
    (t.2.trans ((Rec.equalPasses p _ _ l).trans r))

theorem result (h : valid f j) (e : f j=.feedback b) :
    run (row (seed f)) (time f (j+1) 0) (site f (j+1) 0)=
      (positive (value f j) || b) := by
  have t : valid f (j+1) := by
    intro i hi
    by_cases p : i=j
    · subst i;rw [e];intro g;contradiction
    exact h i (by omega)
  rw [zero t,value,e,Op.execute,nor]
  cases positive (value f j) <;> cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount

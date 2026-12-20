import Rule30.BobbinRelayRailProfileSeed

/-!
From a single generated cell to infinitely many later reads. The
readouts use a moving site and a sparse schedule. There is one
untouched Rule 30 orbit for each input. Each diagnostic orbit has
exactly one possible edit, at the initial write.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
open RingScan Carry Shadow.Control
set_option Elab.async false

def runUp (y v : Bool) (n : Nat) (s : Tape) :=
  passes (change y v (blank (count n) s)) (depth n)

def stopAt (n : Nat) := 21+36*count n

theorem stored (y v : Bool) (n : Nat) (s : Tape) :
    Carries (runUp y v n s) (stopAt n) (odd v) s := by
  have h := start y v (blank (4*n) (packed false s))
  have e := (between (repeatFour n h)).2
  rw [←passes_add,←passes_add,←blankAdd,show 12+(12*n+3)=depth n by unfold depth count;omega,
    show 165+144*n+36=stopAt n by unfold stopAt count;omega] at e
  rw [runUp,show count n=(4+4*n)+1 by unfold count;omega,blankAdd]
  exact e

theorem unveil {x : Tape} {k : Nat} {v : Bool}
    (h : trace x (k+1) 16=odd v) : passes x 13 k=(!v) := by
  rw [show 16=12+4 by decide,join,latent] at h
  have a := (front (k:=1) (List.append_inj h (size _ _ 12)).2).1
  have b : state (passes x 12) (k+1)=(key (hidden v)).1 := congrArg Prod.fst a
  change (state (passes x 12) (k+1)).bit=_
  rw [b];cases v <;> rfl

def source (y : Bool) (s : Tape) := row (entry y s)
def diagnostic (y v : Bool) (s : Tape) := Rec.trial (source y s) 1 (-2) v

theorem input (s : Tape) (i : Int) : source false s i≠source true s i ↔ i= -1 := by
  by_cases h : i>0
  · simp [source,row,h,show i≠ -1 by omega]
  rw [source,source,row,row,if_neg h,if_neg h,differs];omega

theorem write (y : Bool) (s : Tape) :
    source y s (-2)=false ∧ run (source y s) 1 (-2)=y := by
  have h := congrFun (run_eq (entry y s) 1) 3
  exact ⟨(clear y s).1,h.trans (clear y s).2⟩

theorem only (y v : Bool) (s : Tape) (i : Int) :
    diagnostic y v s i≠run (source y s) 1 i ↔ i= -2 ∧ v≠y := by
  by_cases e : i= -2
  · subst i;simp [diagnostic,Rec.trial,(write y s).2]
  simp [diagnostic,Rec.trial,e]

theorem ordinary (y : Bool) (s : Tape) : diagnostic y y s=run (source y s) 1 := by
  funext i;exact Decidable.byContradiction (fun h => (only _ _ _ _ |>.mp h).2 rfl)

theorem inspect (y v : Bool) (s : Tape) (d k i : Nat) (h : k≤d) (l : i<d) :
    run (diagnostic y v s) (date d k) (↑(1+date d k : Nat)-↑i)=
      passes (change y v s) k i := by
  have e := Rec.placed (entry y s) 3 1 v (1+date d k) i (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq (entry y s) 1] at e
  exact e.symm.trans (observe _ _ _ _ h l)

def constant : Tape := stock (fun _ => false) 0

theorem extend (k : Nat) : constant=blank k constant := by
  have e : constant=packed false constant := by
    apply (Rail.expose (fun _ => false) 0).trans
    unfold constant
    exact congrArg (packed false) (Rail.equal (f:=fun _ => false) (g:=fun _ => false)
      (j:=0+1) (k:=0) (fun _ => rfl))
  induction k with
  | zero => rfl
  | succ k ih => rw [blank,←ih,←e]

def delay (n : Nat) := date (stopAt n) (depth n+13)
def time (n : Nat) := 1+delay n
def site (n : Nat) : Int := ↑(time n)-↑(stopAt n-1 : Nat)

theorem order (n : Nat) : time n<time (n+1) := by
  apply Nat.add_lt_add_left
  rw [delay,delay,show depth (n+1)+13=depth n+13+12 by unfold depth count;omega]
  exact (Rec.elapsed constant _ _ _ _ 0 (by unfold stopAt depth count;omega)
    (by unfold stopAt count;omega) (by unfold stopAt;omega)).1

theorem forced (y v : Bool) (n : Nat) :
    run (diagnostic y v constant) (delay n) (site n)=(!v) := by
  have h := (stored y v n constant).known
  have p : stopAt n=stopAt n-1+1 := by unfold stopAt;omega
  rw [p] at h
  have a := unveil h
  rw [runUp,←extend,←passes_add] at a
  exact (inspect _ _ _ _ _ _ (by unfold stopAt depth count;omega)
    (by unfold stopAt;omega)).trans a

theorem unedited (y : Bool) (n : Nat) :
    run (source y constant) (time n) (site n)=(!y) := by
  rw [time,run_add,←ordinary,forced]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed

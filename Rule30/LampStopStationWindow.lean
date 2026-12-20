import Rule30.LampStopStationContact

/-!
At least once in two successive trials the gate is armed to stop
on site 23 alone. The ordinary input is high at the trial boundary,
low one tick later and still low when read. On a comparison copy
restoring only that earlier high gives the unique report.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Map.Ten (Break)
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

/-- Sites 21 through 23 are high, as is at least one of 24 and 25. -/
def openAt (x : Row) := x 21 && x 22 && x 23 && (x 24 || x 25)

variable {x : Row} {k j z : Nat}

private def closed : Nat :=
  0x7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff7f7f7fff

private def both := Look.mask closed &&& Look.miss (Look.mask closed)

private theorem forbidden : Look.miss (Look.miss both)=0 := by decide +kernel

private theorem table : ∀ i : Fin 512,
    closed.testBit i.val=(!(i.val.testBit 0 && i.val.testBit 1 &&
      i.val.testBit 2 && (i.val.testBit 3 || i.val.testBit 4))) := by decide +kernel

private theorem read (h : openAt x=false) :
    (Look.mask closed).testBit (Look.index x)=true := by
  apply Look.spread
  have t := table ⟨_,Look.small x⟩
  dsimp only at t
  rw [Look.read _ (by decide),Look.read _ (by decide),Look.read _ (by decide),
    Look.read _ (by decide),Look.read _ (by decide)] at t
  change closed.testBit (Look.word x)=(!openAt x) at t
  rw [t,h];rfl

private theorem earlier (h : Primed x) (e : eligible x k) (l : j<k)
    (p : z.testBit (Look.index (run x (11*(j+1))))=true) :
    (Look.miss z).testBit (Look.index (run x (11*j)))=true := by
  have m := e j l
  simp only [issued,choice,decide_eq_false_iff_not] at m
  apply Look.cycle (h.visit (fun i w => e i (by omega))) (Classical.byContradiction m)
  rwa [←run_add,←Nat.mul_succ]

/-- After two startup misses, each further miss is either open
or followed by an open trial. The eastern data are arbitrary. -/
theorem everyOther (h : Primed x) (e : eligible x (k+1)) (l : 2≤k) :
    openAt (run x (11*k))=true ∨ openAt (run x (11*(k+1)))=true := by
  cases a : openAt (run x (11*k))
  · cases b : openAt (run x (11*(k+1)))
    · have m := earlier h e (j:=k) (by omega) (read b)
      have v : both.testBit (Look.index (run x (11*k)))=true := by
        rw [both,Nat.testBit_and,m,read a];rfl
      have r := earlier h e (z:=both) (j:=k-1) (by omega)
        (by rw [show k-1+1=k by omega];exact v)
      have s := earlier h e (z:=Look.miss both) (j:=k-2) (by omega)
        (by rw [show k-2+1=k-1 by omega];exact r)
      rw [forbidden,Nat.zero_testBit] at s
      contradiction
    exact Or.inr rfl
  exact Or.inl rfl

private theorem clearInput (h : Primed x) (p : openAt x=true) :
    x 23=true ∧ run x 1 23=false ∧ run x 2 21=true ∧
      run x 2 22=false ∧ run x 2 23=false := by
  have m : x 19=false := ((start h) 30 (by decide)).symm
  have n : x 20=true := ((start h) 31 (by decide)).symm
  simp only [openAt,Bool.and_eq_true] at p
  obtain ⟨⟨⟨u,v⟩,w⟩,r⟩ := p
  have d : run x 1 20=true := by
    change localRule (x 19) (x 20) (x 21)=true
    rw [m,n,u];rfl
  have f : run x 1 21=false := by
    change localRule (x 20) (x 21) (x 22)=false
    rw [n,u,v];rfl
  have g : run x 1 22=false := by
    change localRule (x 21) (x 22) (x 23)=false
    rw [u,v,w];rfl
  have i : run x 1 23=false := by
    change localRule (x 22) (x 23) (x 24)=false
    rw [v,w];rfl
  have j : run x 1 24=false := by
    change localRule (x 23) (x 24) (x 25)=false
    rw [localRule,w,r];rfl
  refine ⟨w,i,?_,?_,?_⟩
  · change localRule (run x 1 20) (run x 1 21) (run x 1 22)=true
    rw [d,f,g];rfl
  · change localRule (run x 1 21) (run x 1 22) (run x 1 23)=false
    rw [f,g,i];rfl
  change localRule (run x 1 22) (run x 1 23) (run x 1 24)=false
  rw [g,i,j];rfl

/-- All fields through ordinary refer to the actual run. The
remaining fields describe a single comparison starting at t+2. -/
structure Window (x : Row) (k : Nat) : Prop where
  pattern : openAt (run x (11*k))=true
  high : run x (11*k) 23=true
  low : run x (11*k+1) 23=false
  data : Contact (run x) k true false false
  ordinary : Primed (run x (next k)) ∧ ∀ t<due k+11,run x t 3=idle t
  onlyC : ∀ i,pins x k true true (11*k+2) i=
    if i=23 then run x (11*k) 23 else run x (11*k+2) i
  trigger : Break (pins x k true true) (due k)
  lost : pins x k true true (11*(k+1)+2) 21=false

theorem window (h : Primed x) (e : eligible x k)
    (p : openAt (run x (11*k))=true) : Window x k := by
  obtain ⟨high,low,a,b,c⟩ := clearInput (h.visit e) p
  rw [←run_add] at low a b c
  have same : pins x k true false=run x := by
    have s : install (run x (11*k)) true false=run x (11*k+2) := by
      funext i
      unfold install
      rw [←run_add]
      split
      · subst i;exact a.symm
      split
      · subst i;exact b.symm
      split
      · subst i;exact c.symm
      rfl
    funext t
    unfold pins
    split
    · rfl
    rw [s,←run_add,Nat.add_sub_of_le (by omega)]
  have q := (independent h e true false).2.2 rfl
  rw [same] at q
  refine ⟨p,high,low,⟨a,b,c,?_⟩,q,?_,(independent h e true true).2.1 rfl rfl,?_⟩
  · change localRule (run x (11*k+2) 21) (run x (11*k+2) 22)
      (run x (11*k+2) 23)=nand true false
    rw [a,b,c];rfl
  · intro i
    unfold pins
    rw [if_neg (by omega),Nat.sub_self,run,install,←run_add,high]
    by_cases f : i=21
    · subst i;rw [if_pos rfl,if_neg (by decide),a]
    by_cases g : i=22
    · subst i;rw [if_neg (by decide),if_pos rfl,if_neg (by decide),b];rfl
    rw [if_neg f,if_neg g]
  have s := pinPath h e true true
  rw [s.after _ (by omega),show 11*(k+1)+2-(11*k+3)=10 by omega]
  exact inhibits s.out (separate (h.visit e) true true).2

theorem opportunities (h : Primed x) (e : eligible x (k+1)) (l : 2≤k) :
    Window x k ∨ Window x (k+1) := by
  rcases everyOther h e l with p|p
  · exact Or.inl (window h (fun j hj => e j (by omega)) p)
  exact Or.inr (window h e p)

/-- Immediately before every warm issue there is a literal open
window. The actual C goes from low on one read to high on the next.
The two separate early comparisons act at C and G respectively. -/
theorem beforeIssue (h : Primed x) (f : First (issued x) (k+1)) (l : 2≤k) :
    Window x k ∧ C x (k+1)=true := by
  have d := (ordinary h f.2 (by omega)).2.2.1
  rw [f.1,eq_comm,Bool.and_eq_true] at d
  refine ⟨?_,d.2⟩
  rcases opportunities h f.2 l with p|p
  · exact p
  exact False.elim (Bool.false_ne_true (p.data.2.2.1.symm.trans d.2))

theorem consecutive (h : Primed x) (f : First (issued x) (k+1)) (l : 3≤k) :
    Window x k ∧ Loop x k := ⟨(beforeIssue h f (by omega)).1,loop h f l⟩

end Rule30.LampStop.Station

import Rule30.LampStopStationInstantEdit

/-!
At tick 91 the stored queue has zero, one or two pairs. Its emptiness
is an actual gate input to the alarm path. Changing a write at tick
30 can prevent the alarm forever. On that comparison copy, changing
just the resulting gate cell at tick 91 restores the original alarm.
-/
namespace Rule30.LampStop.Station.Instant
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Cadence
open Quick.Stop.Free.Port.Triplet (Word Cfg before)
open Quick.Stop.Free.Port.Map.Ten (Break marker)
set_option Elab.async false
set_option maxRecDepth 700
set_option maxHeartbeats 5000000

private theorem held (a b c d : Bool) : eligible (Plane.board a b c d) 8 :=
  (Plane.load a b c d).clock (fourth true b true d)

private theorem left {x : Row} {k : Nat} (h : Primed x) (e : eligible x k) (l : 3≤k) :
    run x (11*k+3) 21=false := ((actual h e l).out.frame 29 (by decide)).symm

private theorem latch {y : Row} {b d out : Bool} (m : (observe y).halt=(!(b || d)))
    (l : y 21=false) (g : out=(!y 22)) :
    (observe y).x21=false ∧ (observe y).x22=(b || d) ∧
    (observe y).halt=(!(b || d)) ∧ out=(observe y).halt := by
  refine ⟨l,?_,m,?_⟩
  · change (!y 21 && !y 22)=_ at m
    rw [l,Bool.not_false,Bool.true_and] at m
    exact Bool.not_inj m
  change _=(!y 21 && !y 22)
  rw [l,Bool.not_false,Bool.true_and,g]

/-- The same current row gives all queued symbols and the bit
that drives the physical site-3 alarm. -/
theorem stored (a b c d : Bool) :
    let x := Plane.board a b c d
    let p := observe (run x 91)
    p.tape=pair b ++ pair d ∧ p.x21=false ∧ p.x22=(b || d) ∧
    p.halt=(!(b || d)) ∧ run x 120 3=p.halt := by
  have r := correct (fourth a b c d)
  change reads (observe (run (Plane.board a b c d) 91)) false _ at r
  have t : (stateAt [a,b,c,d] 4).tape=pair b ++ pair d := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have m : (observe (run (Plane.board a b c d) 91)).halt=(!(b || d)) := by
    rw [r.2.2,t]
    cases b <;> cases d <;> rfl
  have h := (Plane.load a b c d).warm
  have e := held a b c d
  have l := left h e (by decide)
  have g := (response h e (actual h e (by decide))).1
  change run (Plane.board a b c d) 91 21=false at l
  change run (Plane.board a b c d) 120 3=(!run (Plane.board a b c d) 91 22) at g
  exact ⟨r.2.1.trans t,latch m l g⟩

theorem drive (a b c d : Bool) :
    let x := Plane.board a b c d
    Break (force x 8 false) 120 ∧
    Primed (force x 8 true 99) ∧ ∀ t<131,force x 8 true t 3=idle t :=
  control (Plane.load a b c d).warm (held a b c d) (by decide)

theorem issuedAt (a c : Bool) :
    Window (Plane.original a c) 7 ∧ Loop (Plane.original a c) 7 := by
  have h := Plane.load a false c false
  exact consecutive h.warm (h.finish (k:=4) ⟨fourth _ _ _ _,rfl⟩).1 (by decide)

private theorem following (a c : Bool) (t : Nat) (l : 44≤t) :
    Plane.orbit a c t=run (Plane.after a c) (t-44) := by
  rw [Plane.orbit,if_neg (by omega),Plane.after,←run_add,show 14+(t-44)=t-30 by omega]

private theorem calm (a c : Bool) : eligible (Plane.after a c) 4 :=
  (Plane.rejoin a c).clock (k:=2) (fun i _ h => Plane.ongoing ⟨i,h⟩)

theorem inhibited (a c : Bool) :
    (observe (Plane.orbit a c 91)).tape=[false,true] ∧
    Plane.orbit a c 91 21=false ∧ Plane.orbit a c 91 22=true ∧
    (∀ t,Plane.orbit a c t 3=idle t) := by
  have p := (switch a c).2.2.2.2.1 0
  have h := (Plane.rejoin a c).warm
  have l := left h (calm a c) (by decide)
  have q := (response h (calm a c) (actual h (calm a c) (by decide))).1
  have v := Plane.clock a c 120
  rw [following a c 120 (by decide),show idle 120=false by decide] at v
  change run _ (120-44) 3=(!run _ (91-44) 22) at q
  rw [v,eq_comm,Bool.not_eq_false'] at q
  refine ⟨p,?_,?_,Plane.clock a c⟩
  · rw [following _ _ _ (by decide)];exact l
  rw [following _ _ _ (by decide)];exact q

def rescue (a c : Bool) : Recording := fun t =>
  if t<91 then Plane.orbit a c t else run (put (Plane.orbit a c 91) false) (t-91)

theorem restored (a c : Bool) (i : Int) :
    rescue a c 91 i≠Plane.orbit a c 91 i ↔ i=22 := by
  rw [rescue,if_neg (by decide),Nat.sub_self,run,put]
  by_cases e : i=22
  · subst i;rw [if_pos rfl,(inhibited a c).2.2.1];decide
  rw [if_neg e]
  simp [e]

private theorem shifted (a c : Bool) (t : Nat) (l : 44≤t) :
    rescue a c t=force (Plane.after a c) 4 false (t-44) := by
  unfold rescue force
  by_cases m : t<91
  · rw [if_pos m,if_pos (by omega),following _ _ _ l]
  rw [if_neg m,if_neg (by omega),following a c 91 (by decide),
    show t-44-(11*4+3)=t-91 by omega]

private theorem past (a c : Bool) (t : Nat) (l : t<44) (i : Int) (u : i≤4) :
    rescue a c t i=run (Plane.original a c) t i := by
  rw [rescue,if_pos (by omega),Plane.orbit]
  split
  · rfl
  conv => rhs;rw [show t=30+(t-30) by omega,run_add]
  apply light_cone
  intro j _ v
  rw [Plane.altered,Triplet.flip,if_neg (by omega)]

/-- The first intervention leaves a live queue. Restoring the
original gate low on its own recovers the unique original report.
The second intervention need not preserve the queue encoding. -/
theorem rescued (a c : Bool) : Break (rescue a c) 120 := by
  have r := (control (Plane.rejoin a c).warm (calm a c) (by decide)).1
  have b : ∀ t<120,rescue a c t 3=idle t := by
    intro t l
    by_cases u : t<44
    · rw [rescue,if_pos (by omega),Plane.clock]
    rw [shifted _ _ _ (by omega),r.1 _ (by unfold due;omega),idle,idle,
      show (t-44)%11=t%11 by omega]
  refine ⟨b,?_,?_,?_⟩
  · intro t
    by_cases l : t<48
    · exact iff_of_false (Tandem.quiet (fun i v => b i (by omega))) (by omega)
    have v := r.2.1 (t-44)
    rw [marker,shifted _ _ _ (by omega),shifted _ _ _ (by omega),shifted _ _ _ (by omega),
      shifted _ _ _ (by omega),shifted _ _ _ (by omega),
      show t-4-44=t-44-4 by omega,show t-3-44=t-44-3 by omega,
      show t-2-44=t-44-2 by omega,show t-1-44=t-44-1 by omega,
      show (4≤t)=(4≤t-44) by apply propext;omega]
    exact v.trans (by unfold due;omega)
  · intro t
    by_cases l : t<44
    · refine iff_of_false ?_ (by omega)
      intro f
      apply (Port.Queue.protected_until (Plane.load a false c false).warm
        (held a false c false) t (by omega)).2.2
      intro i
      have u : i.val<5 := by simpa [Port.Queue.alarm,Signal.alarm] using i.isLt
      exact (past a c t l (0+↑i.val) (by omega)).symm.trans (f i)
    rw [shifted _ _ _ (by omega),r.2.2.1]
    unfold due;omega
  intro t l
  obtain ⟨j,u,g⟩ := r.2.2.2 (t-44) (by unfold due;omega)
  refine ⟨j,u,?_⟩
  rw [shifted _ _ _ (by omega),shifted _ _ _ (by omega),
    show t+j-44=t-44+j by omega,show t+j+11-44=t-44+j+11 by omega]
  exact g

end Rule30.LampStop.Station.Instant

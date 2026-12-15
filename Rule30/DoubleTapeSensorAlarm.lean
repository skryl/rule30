import Rule30.DoubleTapeSensorClock

/-! Two fixed contiguous words read the current command and its
complement. Every event occurs at a true checkpoint. The first
veto permanently switches the output from active to stopped. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op
open Beacon (watch)
open Rule30.Plan.Packed (pack)
set_option Elab.async false

def reference (q : Bool) := seed q (fun _ => false)
def alarm (q : Bool) := Beacon.matcher (reference q) 105672
def reading (x : Row) (n : Nat) := pack (fun i => run x (period*n+91617) (24+i)) 28
def Active (x : Row) (n : Nat) := x 0=true ∧ ∀ i<n, predicate (reading x i)=true
def Veto (x : Row) := x 0=false ∨ ∃ i, predicate (reading x i)=false

variable {x y : Row} {q : Bool} {n t : Nat}

theorem reference.ready (q : Bool) : Ready (reference q) := seed.ready _ _

theorem alarm.hit : (alarm q).fires y ↔ ∀ i : Int, -105672≤i → i≤1 → y i=reference q i :=
  Beacon.matcher.hit _ _

theorem alarm.command (a : (alarm q).fires y) : y 0=q ∧ y 1=true := by
  have f := alarm.hit.mp a
  exact ⟨f 0 (by decide) (by decide),(f 1 (by decide) (by decide)).trans (reference.ready q).2⟩

theorem Ready.atZero (h : Ready x) (q : Bool) : (alarm q).fires x ↔ x 0=q := by
  refine ⟨fun a => (alarm.command a).1,?_⟩
  intro b
  apply alarm.hit.mpr
  intro i _ hi
  by_cases e : i<0
  · exact (h.1 i e).trans ((reference.ready q).1 i e).symm
  by_cases u : i=0
  · subst i;exact b
  rw [show i=1 by omega,h.2,(reference.ready q).2]

theorem alarm.track (a : (alarm q).fires y) (h : Ready x) (lt : t<period) :
    watch y t=watch x t := by
  let z : Row := fun i => if i<0 then material i else y i
  have g : Ready z := ⟨fun _ hi => if_pos hi,(if_neg (by decide : ¬(1:Int)<0)).trans
    (alarm.command a).2⟩
  have e (i : Int) (lo : -105672≤i) : y i=z i := by
    unfold z
    split
    · exact (alarm.hit.mp a i lo (by omega)).trans ((reference.ready q).1 i (by omega))
    rfl
  apply Eq.trans _ ((g.rotate h t).trans (h.rotate h t).symm)
  unfold period at lt
  have l (i : Int) (lo : -14000≤i) : run y t i=run z t i :=
    light_cone (fun _ _ _ => e _ (by omega))
  rw [watch,watch,l (-14000) (by decide),l (-13999) (by decide)]

theorem Ready.detect (h : Ready x) (q : Bool) (t : Nat) :
    (alarm q).fires (run x t) ↔ ∃ n, t=period*n ∧ atTurn x n 0=q := by
  constructor
  · intro a
    have d : period ∣ t := by
      apply h.phase
      intro u lt
      rw [Beacon.watch.later]
      exact alarm.track a h lt
    obtain ⟨n,rfl⟩ := d
    exact ⟨n,rfl,(alarm.command a).1⟩
  rintro ⟨n,rfl,f⟩
  exact ((h.all n).atZero q).mpr f

theorem reading.physical (x : Row) (n : Nat) :
    predicate (reading x n)=high (atTurn x n) := by
  have e : reading x n=payload (probe (atTurn x n)) := by
    unfold payload reading
    apply congrArg (fun f => pack f 28)
    funext i
    rw [run_add,probe,shift,atTurn,show (2:Int)+i+22=24+i by omega]
  exact congrArg predicate e

theorem Ready.update (h : Ready x) (n : Nat) :
    atTurn x (n+1) 0=(atTurn x n 0 && predicate (reading x n)) := by
  rw [reading.physical,←(h.all n).next.2,atTurn,Nat.mul_succ,run_add]
  rfl

theorem Ready.active (h : Ready x) (n : Nat) : atTurn x n 0=true ↔ Active x n := by
  induction n with
  | zero => simp [Active,atTurn,run]
  | succ n ih =>
    rw [h.update,Bool.and_eq_true,ih]
    refine ⟨fun ⟨⟨f,g⟩,a⟩ => ⟨f,?_⟩,fun ⟨f,g⟩ =>
      ⟨⟨f,fun _ l => g _ (by omega)⟩,g _ (by omega)⟩⟩
    intro i l
    by_cases e : i=n
    · exact e.symm ▸ a
    exact g _ (by omega)

theorem Ready.rises (h : Ready x) (t : Nat) :
    (alarm true).fires (run x t) ↔ ∃ n, t=period*n ∧ Active x n := by
  simp only [h.detect,h.active]

theorem Ready.falls (h : Ready x) (t : Nat) :
    (alarm false).fires (run x t) ↔ ∃ n, t=period*n ∧ ¬Active x n := by
  simp only [h.detect,←h.active,Bool.not_eq_true]

theorem Ready.veto (h : Ready x) : (alarm false).eventually x ↔ Veto x := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,_,v⟩ := (h.falls t).mp a
    by_cases e : x 0=true
    · right
      exact Classical.byContradiction fun b => v ⟨e,fun i _ => by
        cases q : predicate (reading x i)
        · exact False.elim (b ⟨i,q⟩)
        rfl⟩
    exact Or.inl (by simpa using e)
  rintro (z|⟨n,q⟩)
  · exact ⟨0,(h.atZero false).mpr z⟩
  exact ⟨_,(h.falls _).mpr ⟨n+1,rfl,fun a => Bool.false_ne_true
    (q.symm.trans (a.2 n (by omega)))⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor

import Rule30.WatchHeadCanalTwinGateSignal

/-! The two independently reassignable cells belong to one actual
Rule 30 row. The natural run and all edited copies use the same
clock, tape readouts and four-sample detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet
open Meter.Thirteen
open Two (Data)
set_option Elab.async false

def assign (x : Row) (q : Data) : Row := fun i =>
  if i=26 then q.1 else if i=22 then !q.2 else x i

def copy (x : Row) (q : Data) (t : Nat) :=
  if t<17 then run x t else run (assign (run x 17) q) (t-17)

def Correct (y : Nat → Row) (p : Data) :=
  y 17 26=p.1 ∧ y 17 22=(!p.2) ∧
  (∀k,Split.Covers p k → view (y (17+time k)) k=(Split.current p k).tape) ∧
  ((∃t,Cycle.alarm y t) ↔ Split.halt p) ∧
  (Split.halt p → FirstAt (fun k => CTS.halted (Split.current p k)) (Split.stop p.1) ∧
    report p.1=17+time (Split.stop p.1) ∧ FirstAt (Cycle.alarm y) (report p.1)) ∧
  (¬Split.halt p → ∀t,y t (-3)=beat t)

variable {x : Row} {u v w : Bool} {p : Data} {y : Nat → Row}

theorem Start.pins (h : Start x p) : x 26=p.1 ∧ x 22=(!p.2) := by
  obtain ⟨a,b⟩ : (code p).testBit 25=p.1 ∧ (code p).testBit 21=(!p.2) := by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel
  exact ⟨(h.2 25 (by decide)).symm.trans a,(h.2 21 (by decide)).symm.trans b⟩

theorem Start.edit (h : Start x p) (q : Data) : Start (assign x q) q := by
  have g : ∀i : Fin 26,(code q).testBit i.val=
      (if (1:Int)+↑i.val=26 then q.1 else if (1:Int)+↑i.val=22 then !q.2
        else (code p).testBit i.val) := by
    rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro i;rw [assign,if_neg (by omega),if_neg (by omega),h.1]
  intro i l
  rw [assign,←h.2 i l]
  exact g ⟨_,l⟩

theorem Wired.edited (h : Wired x u v w) (q : Data) : History (copy x q) q := by
  refine ⟨?_,h.start.edit q,?_⟩
  · intro i e; rw [copy,if_pos e,h.early e]
  intro i
  rw [copy,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem Wired.unedited (h : Wired x u v w) : copy x (result u v w)=run x := by
  have f : assign (run x 17) (result u v w)=run x 17 := by
    funext i
    rw [assign]
    split
    · rename_i r; rw [r,h.start.pins.1]
    split
    · rename_i r; rw [r,h.start.pins.2]
    rfl
  funext i
  rw [copy,f]
  split
  · rfl
  rw [←run_add,show 17+(i-17)=i by omega]

theorem History.correct (h : History y p) : Correct y p := by
  refine ⟨h.start.pins.1,h.start.pins.2,?_,?_⟩
  · intro k e; rw [h.future];exact h.start.tape k e
  rw [Split.outcome]
  rcases p with ⟨a,b⟩
  cases b
  · exact ⟨iff_of_false (fun ⟨i,g⟩ => dark (fun k _ => h.live k) g) Bool.false_ne_true,
      fun e => False.elim (Bool.false_ne_true e),fun _ => h.live⟩
  have f := h.rings.2.2.2
  refine ⟨iff_of_true ⟨_,f.1⟩ rfl,fun _ => ⟨Split.first a,?_,f⟩,fun e => False.elim (e rfl)⟩
  rw [atEmpty];rfl

theorem autonomous (u v w : Bool) (e : Row) :
    let x := seed u v w e
    Correct (run x) (result u v w) ∧ ∀q, Correct (copy x q) q := by
  have g := prepared u v w e
  exact ⟨g.history.correct,fun q => (g.edited q).correct⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate

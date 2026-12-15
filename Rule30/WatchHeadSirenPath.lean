import Rule30.WatchHeadSirenOrigin
import Rule30.CompassSirenGate

/-! First-return Queue events after any stationary mounting.
The positions below the tap may have changed. The receiver and the
unbounded succession of events use one installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open CTS (next initial Config)
open Plan (Target)
namespace Mount
variable {p : Program} {w : Word} (m : Mount p w)

def panelOf : Splice := origin m.deck
theorem enabled : m.panelOf.Enabled p := ⟨rfl,rfl⟩
theorem start : m.panelOf.deck 0 w=m.deck.u := loaded _ rfl

def Live (c : Config p) (n : Nat) := m.panelOf.State c (m.deck.row n)
def move (n a : Nat) := m.panelOf.Move p.size (data p).length (m.deck.row n) a

theorem initial : m.Live (CTS.initial p w) 0 := by
  refine ⟨0,?_,?_⟩
  · apply Fin.ext;simp [CTS.initial,phase]
  rw [m.deck.zero]
  exact m.start.symm

theorem steps (c : Config p) (n : Nat) (h : m.Live c n) :
    ((∃ t, m.move n t) ↔ c.tape≠[]) ∧
    ∀ a, m.move n a → 0<a ∧ m.Live (next c) (n+a) := by
  obtain ⟨b,d⟩ := m.panelOf.transition m.enabled h
  refine ⟨b,fun a v => ?_⟩
  rw [Live,m.deck.add]
  exact d a v

inductive Visit : Nat → Nat → Prop
  | start : Visit 0 0
  | more {i n a : Nat} : Visit i n → m.move n a → Visit (i+1) (n+a)

theorem actual {i n : Nat} (h : m.Visit i n) :
    i≤n ∧ m.Live (Siren.after (CTS.initial p w) i) n := by
  induction h with
  | start => exact ⟨Nat.le_refl _,m.initial⟩
  | more g v ih =>
    obtain ⟨a,b⟩ := (m.steps _ _ ih.2).2 _ v
    have := ih.1
    rw [Siren.add]
    exact ⟨by omega,b⟩

theorem existsAt (i : Nat) (g : (Siren.after (CTS.initial p w) i).tape≠[]) :
    ∃ n,m.Visit i n := by
  induction i with
  | zero => exact ⟨0,.start⟩
  | succ i ih =>
    have h : (Siren.after (CTS.initial p w) i).tape≠[] := by
      intro a
      rw [Siren.add,Siren.freeze a] at g
      exact g a
    obtain ⟨n,u⟩ := ih h
    obtain ⟨a,d⟩ := (m.steps _ _ (m.actual u).2).1.mpr h
    exact ⟨n+a,.more u d⟩

theorem observer {p : Target} {w : Word} (e : Mount p.prog w) :
    Halts next p.marked (CTS.initial p.prog w) ↔
      ∃ n,e.panelOf.Report p.prog.size (data p.prog).length p.mark.val n e.deck.u := by
  rw [←e.start]
  exact e.panelOf.marked e.enabled w

theorem physical (n : Nat) (i : Int) :
    m.panelOf.row (launch 0 w+n) i=
      run m.x ((panel p).P*n) (m.d+i+↑((panel p).P*n)) := by
  rw [←m.strobe]
  exact congrFun (aligned m.deck n) i

theorem event {i n : Nat} (h : m.Visit i n) :
    let c := Siren.after (CTS.initial p w) i
    ∃ j, c.phase=phase p j ∧
      (∀ r, run m.x ((panel p).P*n) (m.d+r+↑((panel p).P*n))=m.panelOf.deck j c.tape r) := by
  obtain ⟨j,g,v⟩ := (m.actual h).2
  exact ⟨j,g,fun r => (m.strobe n r).symm.trans (congrFun v r)⟩

end Mount

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower

import Rule30.WatchHeadCanalDirectMoves

/-! Real signal after the first actual productive command.
Diagnostic edits act at the exact later tap position, leaving
every other site at that time unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
open Kind

def capacity : Kind → Nat
  | prior => 198
  | child => 10

def costAfter : Kind → Nat
  | prior => 19464
  | child => 2312

variable (q : Kind) (n : Nat) (b : Bool)

theorem inputCell :
    let x := sender q n b
    site n+↑(pin q)=x.tap (if q=prior then 4 else 1) ∧
    x.x (site n+↑(pin q))=(if q=prior then b else !b) := by
  intro x
  constructor
  · cases q
    · exact (focus prior n b).2.symm
    rw [show x.tap (if child=prior then 4 else 1)=_ from (focus child n b).1]
    simp [tap,pin];omega
  have e : Fast.Top x.x (site n+1) (fuel q b) := upper _ _ _
  have t : 1≤pin q := by cases q <;> decide
  rw [show site n+↑(pin q)=site n+1+↑(pin q-1:Nat) by omega,e]
  cases q <;> cases b <;> decide +kernel

theorem following (d : Nat) :
    let x := sender q n true
    x.RawMove (Fast.shape (prog q)) (x.row (length q true)) d ↔ d=costAfter q := by
  intro x
  have e := (firstMove q n true).2.2.2
  cases q
  · rw [x.rawMove (loaded prior n true) (b:=true) (w:=[false]) e]
    rfl
  rw [x.rawMove (loaded child n true) (b:=true) (w:=[]) e]
  rfl

theorem signal (h : n≤capacity q) :
    let x := sender q n true
    let t := x.P*length q true
    let i := x.tap 4+↑t
    t=time q ∧ i=point q n ∧ run x.x t i=true ∧
    x.Mark 2 1 (x.row (length q true)) ∧
    t<deadline q n ∧ deadline q n<x.P*(length q true+costAfter q) ∧
    Watched.Control.First x.x (deadline q n) ∧
    ¬Watched.alarm.eventually (trial (run x.x t) i false) := by
  intro x t i
  have l : t=time q := by change 2*length q true=_;cases q <;> decide
  have e : i=point q n := by
    unfold i
    rw [show x.tap 4=site n+↑(tap q) from (focus q n true).2,l,contact]
  rw [l,e]
  refine ⟨rfl,rfl,by simpa using (sampled q n true).2,
    (firstMove q n true).2.2.1.mpr rfl,?_,?_,first _ _,fun g => Bool.false_ne_true
    (((edit q n true false).mp g).2)⟩
  · unfold deadline;omega
  change _<2*(length q true+costAfter q)
  cases q <;> simp [deadline,time,size,capacity,length,costAfter] at * <;> omega

theorem common :
    let x := sender prior n b
    x.RawMove (Fast.shape (prog prior)) (x.row 0) 257 ∧
    (CTS.next (source prior b)).tape=[b,false] ∧
    (x.Mark 2 1 (x.row 257) ↔ b=true) ∧
    run x.x 514 (x.tap 4+514)=b ∧
    ∀ v, Watched.alarm.eventually (trial (run x.x 514) (x.tap 4+514) v) ↔
      b=true ∧ v=true := by
  intro x
  have h := firstMove prior n b
  have p : x.tap 4+514=point prior n := by
    rw [show x.tap 4=site n+↑(tap prior) from (focus prior n b).2,contact];rfl
  rw [p]
  exact ⟨h.1,(before prior b).1,h.2.2.1,(sampled prior n b).2,edit prior n b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct

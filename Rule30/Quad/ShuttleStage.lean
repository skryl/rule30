import Rule30.Quad.Shuttle

/-!
A stage makes two excursions. First it stores and restores its
input bit. Then the restored bit goes to a remote NOR with an
independent physical site as its second argument. The output
returns home to supply the next stage. The stride d may be zero.
-/
namespace Rule30.Quad.Shuttle
open Motion (Left Tape)
open FiniteDriver (Machine)
open Radial (nor put)

def ask (v : Tape) := Motion.code v [(true,false)]

variable {x : Row} {j : Int} {v : Tape} {n d : Nat}

theorem issue (h : Left x j (ask v)) :
    Left (step x) j v ∧ step x (j+1)=nor (x (j+1)) (x (j+2)) := by
  have u : x j=true := h.head
  constructor
  · exact h.next (fun p => by rw [u] at p; contradiction)
  rw [step,Int.add_sub_cancel,u,show j+1+1=j+2 by omega,localRule,nor]
  simp

def gate (n : Nat) (v : Tape) := ask (inward n v)
def finish (n : Nat) := 1+delay n

theorem answer (h : Left x (j+mark n) (gate n v)) :
    Left (run x (finish n)) j v ∧
    run x (finish n) (j+1)=nor (x (j+mark n+1)) (x (j+mark n+2)) := by
  obtain ⟨l,r⟩ := issue h
  have w := home l
  rw [finish,run_add]
  exact ⟨w.1,w.2.trans r⟩

structure Stage where
  bank : Nat
  port : Nat
deriving DecidableEq

namespace Stage

def save (p : Stage) := p.bank+1
def read (p : Stage) := p.port+1
def slot (p : Stage) (j : Int) := j+mark p.save
def tap (p : Stage) (j : Int) (d : Nat) := j+↑d+mark p.read

def store (p : Stage) := arrival p.save 0
def restore (p : Stage) := p.store+delay p.save
def access (p : Stage) (d : Nat) := p.restore+arrival p.read d
def duration (p : Stage) (d : Nat) := p.access d+finish p.read

theorem clock (p : Stage) (d : Nat) :
    p.duration d=649+162*(p.bank+p.port)+10*d := by
  unfold duration access restore store arrival finish delay save read
  omega

theorem spatial (p : Stage) (j : Int) (d : Nat) :
    j+14≤p.slot j ∧ j+↑d+14≤p.tap j d := by
  unfold slot tap save read mark
  omega

def probe (p : Stage) (d : Nat) (v : Tape) :=
  launch p.read d (gate p.read v)
def archive (p : Stage) (d : Nat) (v : Tape) :=
  inward p.save (p.probe d v)
def load (p : Stage) (d : Nat) (v : Tape) :=
  launch p.save 0 (p.archive d v)

def device (p : Stage) (d : Nat) :=
  (driver (14+(0+14*p.save))).comp
    ((receiver p.save).comp
      ((driver (14+(d+14*p.read))).comp
        ((MotionDriver.emit [(true,false)]).comp (receiver p.read))))

theorem delayed (p : Stage) (d : Nat) : (p.device d).delayed :=
  (Shuttle.delayed _).comp _

theorem produces (p : Stage) (d : Nat) (v : Tape) :
    (p.device d).run v=p.load d v := by
  rw [device,Machine.combine,drives,Machine.combine,receives,Machine.combine,
    drives,Machine.combine,MotionDriver.emit_ok,receives]
  rfl

end Stage

def circuit (p q : Stage) (d : Nat) := (p.device d).comp (q.device d)
def wire (p q : Stage) (d : Nat) := (circuit p q d).source

private theorem unique (m : Machine) (h : m.delayed) (v : Tape) (e : m.run v=v) :
    v=m.source := by
  have eq (i : Nat) : m.history v i = m.feedback i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have k := (congrFun e i).symm
      rw [Machine.run,ih,h] at k
      rw [Machine.history,ih,k]
      rfl
  funext i
  have k := (congrFun e i).symm
  rw [Machine.run,eq,h] at k
  exact k

theorem rotate (p q : Stage) (d : Nat) : wire p q d=p.load d (wire q p d) := by
  have f := (circuit p q d).fixed ((p.delayed d).comp _)
  change (circuit p q d).run (wire p q d)=wire p q d at f
  rw [circuit,Machine.combine,Stage.produces,Stage.produces] at f
  have u : q.load d (wire p q d)=wire q p d := by
    apply unique (circuit q p d) ((q.delayed d).comp _)
    rw [circuit,Machine.combine,Stage.produces,Stage.produces,f]
  rw [←u]
  exact f.symm

def Ready (x : Row) (j : Int) (p q : Stage) (d : Nat) :=
  Left x j (wire p q d)

variable {p q : Stage}

def Archive (x : Row) (j : Int) (p q : Stage) (d : Nat) :=
  Left x (p.slot j) (p.archive d (wire q p d))

def Restored (x : Row) (j : Int) (p q : Stage) (d : Nat) :=
  Left x j (p.probe d (wire q p d))

def Listen (x : Row) (j : Int) (p q : Stage) (d : Nat) :=
  Left x (p.tap j d) (gate p.read (wire q p d))

def operand (x : Row) (j : Int) (p : Stage) (d : Nat) :=
  run x (p.access d) (p.tap j d+2)

theorem Ready.store (h : Ready x j p q d) :
    Archive (run x p.store) j p q d ∧
    run x p.store (p.slot j+1)=x (j+1) := by
  rw [Ready,rotate p q d] at h
  have u := outward (n:=p.save) (d:=0) h
  rw [Int.natCast_zero,Int.add_zero] at u
  exact u

theorem Archive.restore (h : Archive x j p q d) :
    Restored (run x (delay p.save)) j p q d ∧
    run x (delay p.save) (j+1)=x (p.slot j+1) := home h

theorem Ready.restore (h : Ready x j p q d) :
    Restored (run x p.restore) j p q d ∧
    run x p.restore (j+1)=x (j+1) := by
  have a := h.store.1.restore
  rw [Stage.restore,run_add]
  exact ⟨a.1,a.2.trans h.store.2⟩

theorem Restored.access (h : Restored x j p q d) :
    Listen (run x (arrival p.read d)) j p q d ∧
    run x (arrival p.read d) (p.tap j d+1)=x (j+1) := outward h

theorem Ready.access (h : Ready x j p q d) :
    Listen (run x (p.access d)) j p q d ∧
    run x (p.access d) (p.tap j d+1)=x (j+1) := by
  have a := h.restore.1.access
  rw [Stage.access,run_add]
  exact ⟨a.1,a.2.trans h.restore.2⟩

theorem Listen.commit (h : Listen x j p q d) :
    Ready (run x (finish p.read)) (j+↑d) q p d ∧
    run x (finish p.read) (j+↑d+1)=nor (x (p.tap j d+1)) (x (p.tap j d+2)) :=
  answer h

theorem Ready.commit (h : Ready x j p q d) :
    Ready (run x (p.duration d)) (j+↑d) q p d ∧
    run x (p.duration d) (j+↑d+1)=nor (x (j+1)) (operand x j p d) := by
  have a := h.access.1.commit
  rw [h.access.2] at a
  rw [Stage.duration,run_add]
  exact a

theorem Ready.immediate (h : Ready x j p q d) :
    run x (p.access d+1) (p.tap j d+1)=nor (x (j+1)) (operand x j p d) := by
  have a := (issue h.access.1).2
  rw [h.access.2] at a
  rw [run_add]
  exact a

end Rule30.Quad.Shuttle

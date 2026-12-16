import Rule30.WatchHeadCanalCascadeSource

/-! At tick 48 a single cell on the western side contains
the conjunction of all four independent input bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Packet
open Meter.Thirteen.Two (Data)
open Meter.Thirteen.Link (bearing near)
open Meter.Thirteen

def selected (p q : Data) := p.1 && p.2 && q.1 && q.2
def all : Data := (true,true)
def before (p q : Data) := (scan 12 (pre (packed p q)) 48).getD 0
def cleared := before all all ^^^ 2^39

def reset (x : Row) (n : Nat) := trial (run x 48) (bearing n-1) false

def copy (x : Row) (n t : Nat) :=
  if t<48 then run x t else run (reset x n) (t-48)

set_option maxRecDepth 3000
set_option maxHeartbeats 4500000

theorem setup (p q : Data) :
    scan 12 (pre (packed p q)) 48=some (before p q) ∧
    (before p q).testBit 39=selected p q := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable {x : Row} {n : Nat} {p q : Data}

theorem Start.prepared (h : Start x n p q) :
    trace x (bearing n-41) 12 48 ∧
    Has (run x 48) (bearing n-41+1) 123 (before p q) := by
  have r : Has x (bearing n-41+1) 41 0xb43a3761b3 := by
    have f : ∀i : Fin 41,(0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
      by decide +kernel
    intro i l
    rw [show bearing n-41+1+↑i=bearing n-↑(40-i:Nat) by omega,h.1]
    exact f ⟨_,l⟩
  have a := h.2
  rw [show bearing n+1=bearing n-41+1+↑(41:Nat) by omega] at a
  exact scanned h.1.west (fun i l => r.append a i (by omega)) (setup p q).1

theorem Start.bit (h : Start x n p q) :
    run x 48 (bearing n-1)=selected p q := by
  rw [show bearing n-1=bearing n-41+1+↑(39:Nat) by omega]
  exact (h.prepared.2 39 (by decide)).symm.trans (setup p q).2

theorem Start.unchanged (h : Start x n p q) (v : selected p q=false) : copy x n=run x := by
  funext i
  rw [copy]
  split
  · rfl
  rename_i l
  have g : reset x n=run x 48 := by
    funext d
    rw [reset,trial]
    split
    · rename_i e;rw [e,h.bit,v]
    rfl
  rw [g,←run_add,show 48+(i-48)=i by omega]

theorem Start.modified (h : Start x n all all) :
    Lower (reset x n) (bearing n-41) 60 ∧
    Has (reset x n) (bearing n-41+1) 123 cleared := by
  refine ⟨?_,?_⟩
  · intro i
    rw [reset,trial,if_neg (by omega)]
    exact h.prepared.1.2 i
  intro i l
  rw [cleared,Nat.testBit_xor,Nat.testBit_two_pow,reset,trial]
  by_cases e : i=39
  · subst i
    rw [(setup all all).2,if_pos (by omega)]
    decide
  rw [if_neg (by omega),h.prepared.2 i l]
  simp [Ne.symm e]

theorem Start.short (h : Start x n all all) :
    trace (reset x n) (bearing n-41) 60 107 ∧
    Pulse (run (reset x n) 107) (bearing n-41) := by
  let z := (scan 60 cleared 107).getD 0
  have e : scan 60 cleared 107=some z ∧ agree 16 z 0xadb=true := by
    unfold z;decide +kernel
  have r := scanned (m:=16) h.modified.1 h.modified.2 e.1
  exact ⟨r.1,r.1.2.phase (by decide),r.2.replace (by decide) e.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade

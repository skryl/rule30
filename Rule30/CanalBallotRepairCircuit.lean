import Rule30.CanalBallotRepairFacts
import Rule30.CanalBallotTrainVeto

/-! A repair station. Two matching masks regenerate the next complete
inlet. One flip at either port suppresses all western contacts. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Screen (Seen Clear)
set_option Elab.async false

def Ready (x : Row) (d : Int) := Seen x d 45 88 head
def Mid (x : Row) (d : Int) (u : Bool) := Seen x d 65 79 (second u)
def Exit (x : Row) (d : Int) (u : Bool) := Seen x d 11 56 (front u)

def firstRow (x : Row) (d : Int) (u : Bool) := Gate.switch x (d+26) u
def lastRow (x : Row) (d : Int) (u v : Bool) :=
  Gate.switch (run (firstRow x d u) 20) (d+19) v
def path (x : Row) (d : Int) (u v : Bool) (i : Nat) : Row :=
  if i<20 then run (firstRow x d u) i else run (lastRow x d u v) (i-20)

variable {x : Row} {d : Int} {u v : Bool} {f t n j z k : Nat}

theorem provide (h : Seen x d t n z) (hn : 6≤n) :
    (band n z).holds x d := by
  refine ⟨z>>>(n-6),by simp [band],?_⟩
  rw [Stage.val,Stage.width,band]
  dsimp only
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_add_div,Nat.sub_add_cancel hn]
  exact h.2

theorem setBit (h : Seen x d t n z) (u : Bool) (j : Nat) :
    Seen (Gate.switch x (d+1+↑j) u) d t n (change z j u) := by
  cases u
  · simpa [Gate.ordinary,change] using h
  simpa [change,Nat.shiftLeft_eq] using Train.edit h j

theorem project (h : Seen x d t n z) (hn : 6≤n)
    (c : Screen.check k (· == f) j t (band n z)=true) :
    Clear (run x) 0 j d ∧ Seen (run x j) d (t+j) k f := by
  simpa only [Nat.zero_add] using
    Screen.transmit (Screen.ordinary x 0 _ _) h.1 (provide h hn) c

theorem train (h : Train.Ready x d) :
    Clear (run x) 0 33 (d-41) ∧ Ready (run x 33) (d-41) := by
  have l : Seen x d 11 55 0x6f26a341940adb := by
    have m : ∀i : Fin 55,(0x6f26a341940adb:Nat).testBit i.val=Train.word.testBit i.val :=
      by decide +kernel
    exact ⟨h.1,fun i a => (m ⟨i,a⟩).trans (h.2 i (by omega))⟩
  have s := Train.slide (r:=12) (w:=0xb43a3761b3) l (by decide +kernel) (by decide)
  exact project s (by decide) start

theorem Ready.mid (h : Ready x d) (u : Bool) :
    Clear (run (firstRow x d u)) 0 20 d ∧
    Mid (run (firstRow x d u) 20) d u := by
  have r := setBit h u 25
  rw [show d+1+↑(25:Nat)=d+26 by omega] at r
  exact project r (by decide) (next u)

theorem Ready.last (h : Ready x d) (u v : Bool) :
    Seen (lastRow x d u v) d 65 79 (change (second u) 18 v) := by
  have r := setBit (h.mid u).2 v 18
  rw [show d+1+↑(18:Nat)=d+19 by omega] at r
  exact r

theorem Ready.closed (h : Ready x d) (u : Bool) :
    Off (lastRow x d u (!u)) d ∧
    Locked (run (lastRow x d u (!u)) (wait u)) d (65+wait u) := by
  obtain ⟨q,r⟩ := project (h.last u (!u)) (by decide) (veto u)
  exact Train.disabled q r (by cases u <;> decide)

theorem genuine (x : Row) (d : Int) : path x d false false=run x := by
  funext i
  simp only [path,lastRow,firstRow,Gate.ordinary,←run_add]
  split
  · rfl
  rw [show 20+(i-20)=i by omega]

theorem after (x : Row) (d : Int) (u v : Bool) (i : Nat) :
    path x d u v (20+i)=run (lastRow x d u v) i := by
  rw [path,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Ready.early (h : Ready x d) (u v : Bool) (l : t<20) (k : Nat) :
    ¬hit (path x d u v t) (d-41*↑k) := by
  rw [path,if_pos l]
  simpa only [Nat.zero_add] using (h.mid u).1 t l k

theorem Ready.stop (h : Ready x d) (u : Bool) (k i : Nat) :
    ¬hit (path x d u (!u) i) (d-41*↑k) := by
  by_cases l : i<20
  · exact h.early _ _ l k
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [after]
  exact (h.closed u).1 k a

theorem Ready.emit (h : Ready x d) (u : Bool) :
    Clear (path x d u u) 0 96 d ∧ Exit (path x d u u 96) d u := by
  cases u
  · rw [genuine]
    obtain ⟨q,r⟩ := project h (by decide) normal
    exact ⟨q,r.1.phase (by decide),r.2⟩
  obtain ⟨q,r⟩ := project (h.last true true) (by decide) rescue
  refine ⟨?_,r.1.phase (by decide),r.2⟩
  intro i a k
  rw [Nat.zero_add]
  by_cases e : i<20
  · exact h.early _ _ e k
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [after]
  simpa only [Nat.zero_add] using q b (by omega) k

theorem Exit.pulse (h : Exit x d u) : Pulse x d := by
  have m : ∀i : Fin 16,(0xadb:Nat).testBit i.val=(front u).testBit i.val := by
    cases u <;> decide +kernel
  exact ⟨h.1,fun i a => (m ⟨i,a⟩).trans (h.2 i (by omega))⟩

theorem Exit.reset (h : Exit x d u) :
    Clear (run x) 0 162 (d-82) ∧ Ready (run x 162) (d-82) := by
  have q := Train.slide (r:=12) (w:=0xb43a3761b3) h (by decide +kernel) (by decide)
  have r := Train.slide (r:=13) (w:=0x1964b51329c) q (by decide +kernel) (by decide)
  rw [show d-41-41=d-82 by omega] at r
  have s : Seen x (d-82) 13 138 (shifted u) := by
    cases u <;> exact r
  obtain ⟨a,m⟩ := project s (by decide) (renew u)
  exact ⟨a,m.1.phase (by decide),m.2⟩

theorem later (x : Row) (d : Int) (u v : Bool) (i : Nat) :
    path x d u v (96+i)=run (path x d u v 96) i := by
  rw [show 96=20+76 by decide,Nat.add_assoc,after,after,run_add]

theorem Ready.repeat (h : Ready x d) (u : Bool) :
    Clear (path x d u u) 0 258 (d-82) ∧ Ready (path x d u u 258) (d-82) := by
  obtain ⟨a,b⟩ := h.emit u
  obtain ⟨q,r⟩ := b.reset
  rw [show 258=96+162 by decide,later]
  refine ⟨?_,r⟩
  intro i g k
  rw [Nat.zero_add]
  by_cases l : i<96
  · simpa only [Nat.zero_add,show d-41*↑(k+2:Nat)=d-82-41*↑k by omega] using a i l (k+2)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [later]
  simpa only [Nat.zero_add] using q m (by omega) k

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair

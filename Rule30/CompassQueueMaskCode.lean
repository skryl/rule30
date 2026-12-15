import Rule30.CompassQueueMaskBoard

/-!
One encoding on the period-155 left and all-zero right backgrounds.
The two unary fields are the requested number of preceding growth
commands and the minimum extra wait. All other bits are the source tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)
open CTS (initial next halted)
open Degree (grow)
open Station.Choice (field split)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.Report)

def input (r wait : Nat) (w : Word) := field r (field wait w)
def command (z : Word) :=
  let a := split z
  let b := split a.2
  Degree.bits a.1 (capture b.2.length a.1 b.1) (payload a.1 b.1 b.2)

def via (e : Encoding) (f : Word → Word) : Encoding :=
  { e with start := fun z => e.start (f z), data := fun z => e.data (f z) }

theorem row (e : Encoding) (f : Word → Word) (z : Word) :
    (via e f).row z=e.row (f z) := rfl

def code := via Degree.code command

theorem encoded (r wait : Nat) (w : Word) : code.row (input r wait w)=board r wait w := by
  rw [board,Degree.board,code,row]
  simp only [command,input,Station.Choice.back]

theorem exact (r wait : Nat) (w : Word) :
    alarm.eventually (code.row (input r wait w)) ↔ Halts next halted (initial grow w) := by
  rw [encoded,detects]

def date (m r wait : Nat) := Degree.tick (capture m r wait)
def arrival (m r wait : Nat) := Station.due (date m r wait)
def position (m r wait : Nat) := Degree.site (capture m r wait)
def meeting (r wait : Nat) (w : Word) :=
  run (code.row (input r wait w)) (date w.length r wait)

theorem order (m r wait : Nat) : wait<date m r wait ∧ date m r wait<arrival m r wait := by
  refine ⟨?_,Station.late _⟩
  have h := delayed m r wait
  have := Nat.two_pow_pos (Degree.k (width m r wait) r)
  rw [Degree.beginAt] at h
  rw [date,Degree.tick,Degree.period]
  omega

theorem shared (r wait : Nat) {v w : Word} (e : v.length=w.length)
    (i : Int) (l : i<position w.length r wait) :
    meeting r wait v i=meeting r wait w i := by
  rw [meeting,meeting,encoded,encoded,board,board,e]
  exact Degree.neutral _ _ _ _ _ l

theorem readAt (r wait : Nat) (w : Word) :
    meeting r wait w (position w.length r wait)=true ↔ Halts next halted (initial grow w) := by
  rw [meeting,encoded,source]
  exact captured ..

theorem singleCell (r wait : Nat) (w : Word) :
    let x := meeting r wait w
    ∃ y : Row, (∀ i, y i=if i=position w.length r wait then !(x i) else x i) ∧
      (alarm.eventually y ↔ ¬alarm.eventually x) := by
  rw [meeting,encoded]
  exact Degree.causal ..

theorem common (m r wait : Nat) :
    ∀ w : Word, w.length=m →
      Ray.Report (code.row (input r wait w)) (arrival m r wait) (decide (true∉w)) := by
  intro w e
  rw [←e,encoded]
  exact reports ..

theorem unbounded (m bound : Nat) :
    ∃ r d, bound<r ∧ bound<d ∧ ∀ w : Word, w.length=m →
      Ray.Report (code.row (input r bound w)) d (decide (true∉w)) := by
  let r := bound+1
  have h := order m r bound
  exact ⟨r,arrival m r bound,Nat.lt_succ_self _,by omega,common m r bound⟩

theorem copied (r wait : Nat) (w : Word) :
    ∃ a b : Word, payload r wait w=a++w++b := by
  have h := (positive (Q:=8^(max 1 w.length)) (Nat.pow_pos (by decide)) _).mp
    (successful w.length r wait).1
  unfold payload
  generalize choice w.length r wait=c at *
  generalize c.mask=u at *
  induction u with
  | nil => simp at h
  | cons b u ih =>
    cases b with
    | true =>
      by_cases e : w=[]
      · subst w
        exact ⟨[],_,rfl⟩
      exact ⟨[],tape (literal w) u,by simp [tape,literal,e]⟩
    | false =>
      obtain ⟨a,b,e⟩ := ih (by simpa using h)
      exact ⟨blanks (literal w).length++a,b,by simp [tape,e,List.append_assoc]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask

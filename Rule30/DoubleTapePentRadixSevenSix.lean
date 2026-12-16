import Rule30.DoubleTapePentRadixSevenRestart

/-! At arbitrarily late turns of the six-rule nonempty cycle, an
actual generated 011 is accepted as the next input. Clearing just
the middle output changes it to 001. Clearing the corresponding
input instead gives the same alarm dates. Clearing the earlier
enable cancels the entire appendant and stops three turns sooner. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven.Six
open Queue.Six (program fitsAll)
open Queue (tape)
open Ivy.Fifo (line)

def rules := Ivy.Fifo.table program
def base (b : Nat) := 3+12*b
def Live (x : Row) := Loaded x program (tape 2)
def cancel (x : Row) (b : Nat) :=
  splice x (switched (orbit x (base b)) false) (base b) 64452
def early (x : Row) (b : Nat) :=
  splice x (onWrite (orbit x (base b)) false) (base b) 67104
def late (x : Row) (b : Nat) :=
  splice x (onRead (orbit x (base b+1)) false) (base b+1) 61800
def Reports (f : Nat → Row) (n : Nat) := ∀t,
  (Seen f t ↔ ∃r,n≤r ∧ t=anchor r) ∧ (detector.fires (f t) ↔ ∃r,n≤r ∧ t=anchor r)

variable {x : Row}

theorem rule (b n : Nat) : rules (base b+n)=rules (3+n) := by
  unfold rules Ivy.Fifo.table
  apply congrArg program.rules
  apply Fin.ext
  change (base b+n)%6=(3+n)%6
  unfold base
  omega

theorem app (b : Nat) : rules (base b)=[false,true,true] := rule b 0

theorem quiet (g : Live x) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) ∧ run x (t+417222) sensor=run x t sensor := by
  have a (k : Nat) : line program (tape 2) k≠[] := by
    rw [ne_eq,Queue.Six.empty]
    exact Bool.false_ne_true
  refine ⟨?_,?_,Loaded.heartbeat g (fitsAll 2) a t⟩
  · rw [Loaded.vertical g (fitsAll 2)]
    rintro ⟨r,_,e⟩
    exact a _ e
  rw [Loaded.spatial g (fitsAll 2)]
  rintro ⟨r,_,e⟩
  exact a _ e

theorem source (g : Live x) (b : Nat) : Ready (orbit x (base b)) rules (base b) 0 := by
  have h := Loaded.after g (fitsAll 2) (base b)
  have e : Queue.Six.slot (base b)=3 := by
    apply Fin.ext
    change (if base b<3 then base b else 3+(base b-3)%12)=3
    unfold base
    split <;> omega
  rw [Queue.Six.follows,e] at h
  exact h

theorem next (g : Live x) (b : Nat) : Ready (orbit x (base b+1)) rules (base b+1) 7 := by
  have h := (source g b).next
  rw [app,orbit,←run_add,←Nat.mul_succ] at h
  exact h

theorem generated (g : Live x) (b : Nat) :
    let u := orbit x (base b)
    let v := orbit x (base b+1)
    run u 64452 2354=true ∧
    (run u 65778 1742,run u 67104 1130,run u 68430 518)=(false,true,true) ∧
    (run v 60474 4190,run v 61800 3578,run v 63126 2966)=(false,true,true) := by
  have h := (source g b).round.seven
  rw [app] at h
  have q := (next g b).consumed.2.2.2
  exact ⟨h.2.2.2.1,by rw [h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2];rfl,
    by rw [q.1,q.2.1,q.2.2];rfl⟩

def tracks := Station.maps (stream rules)

theorem onward (n r : Nat) (i : Value) :
    state tracks n i (r+1)=state tracks (n+1) (update (rules n) i) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [state,ih,state,show n+(r+1)=n+1+r by omega]

theorem stopped (n r : Nat) : state tracks n 4 r=4 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [state,ih];rfl

theorem readStop (b r : Nat) : state tracks (base b+2) 6 r=4 ↔ 2≤r := by
  cases r with
  | zero => simp [state]
  | succ r =>
    rw [onward,rule]
    change state tracks (base b+3) 0 r=4 ↔ 2≤r+1
    cases r with
    | zero => simp [state]
    | succ r =>
      rw [onward,rule]
      change state tracks (base b+4) 4 r=4 ↔ 2≤r+1+1
      rw [stopped]
      exact iff_of_true rfl (by omega)

theorem writeStop (b r : Nat) : state tracks (base b+1) 5 r=4 ↔ 3≤r := by
  cases r with
  | zero => simp [state]
  | succ r =>
    rw [onward,rule]
    change state tracks (base b+2) 6 r=4 ↔ 3≤r+1
    rw [readStop]
    omega

theorem schedule {z : Row} {k a d m : Nat} {j : Value}
    (g : Restart x z k a d rules 2 j) (s : ∀r,state tracks (k+1) j r=4 ↔ m≤r) :
    Reports (splice x z k a) (k+1+m) := by
  intro t
  have e : (∃r,t=anchor (k+1+r) ∧ state tracks (k+1) j r=4) ↔
      ∃r,k+1+m≤r ∧ t=anchor r := by
    constructor
    · rintro ⟨r,u,v⟩
      exact ⟨k+1+r,Nat.add_le_add_left ((s r).mp v) _,u⟩
    rintro ⟨r,u,v⟩
    exact ⟨r-(k+1),by rw [Nat.add_sub_of_le (by omega)];exact v,(s _).mpr (by omega)⟩
  exact ⟨(g.vertical t).trans e,(g.spatial t).trans e⟩

theorem cancelReport (g : Live x) (b : Nat) : Reports (cancel x b) (base b+1) := by
  have h := ((source g b).changeBranch false).2.1
  rw [app] at h
  exact schedule (m:=0) (j:=4) (d:=5085)
    ⟨g,fun t => (quiet g t).1,h,by decide,by decide⟩ (fun r => iff_of_true (stopped _ r) (Nat.zero_le r))

theorem earlyReport (g : Live x) (b : Nat) : Reports (early x b) (base b+4) := by
  have h := (source g b).onWrite false
  rw [app] at h
  exact schedule (d:=2433) ⟨g,fun t => (quiet g t).1,h,by decide,by decide⟩ (writeStop b)

theorem lateReport (g : Live x) (b : Nat) : Reports (late x b) (base b+4) := by
  have h := (next g b).onRead false
  rw [rule] at h
  exact schedule (k:=base b+1) (d:=7737)
    ⟨g,fun t => (quiet g t).1,h,by decide,by decide⟩ (readStop b)

theorem experiment :
    ∃e : Encoding,(∀i : Value,Loaded (e.row (tape i)) program (tape i)) ∧
      ∀b,
          let x := e.row (tape 2)
          Reports (cancel x b) (base b+1) ∧
          Reports (early x b) (base b+4) ∧ Reports (late x b) (base b+4) := by
  obtain ⟨e,h⟩ := installation program
  exact ⟨e,fun _ => h _,fun b => ⟨cancelReport (h _) b,earlyReport (h _) b,lateReport (h _) b⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Seven.Six

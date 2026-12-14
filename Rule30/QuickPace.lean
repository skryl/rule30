import Rule30.QuickCapture

/-!
A single eight-cell pattern schedules a NAND of two adjacent cells.
The result goes through the actual register and sets the next occurrence
of the very same pattern, exactly eight or sixteen ticks later. It takes
only one edit to the transfer latch to select either interval.
-/
namespace Rule30.Quick.Pace
open Return (Safe resume start)

def clocked : Detector := ⟨-6,[false,false,true,false,true,false,true,false],by decide⟩

def Sync (u : Row) : Prop :=
  u (-6)=false ∧ u (-5)=false ∧ u (-4)=true ∧ u (-3)=false ∧
  u (-2)=true ∧ u (-1)=false ∧ u 0=true

theorem fires (u : Row) : clocked.fires u ↔ Sync u ∧ u 1=false := by
  constructor
  · intro a
    exact ⟨⟨a ⟨0,by decide⟩,a ⟨1,by decide⟩,a ⟨2,by decide⟩,a ⟨3,by decide⟩,
      a ⟨4,by decide⟩,a ⟨5,by decide⟩,a ⟨6,by decide⟩⟩,a ⟨7,by decide⟩⟩
  rintro ⟨⟨a,b,c,d,e,f,g⟩,h⟩ ⟨i,l⟩
  change i<8 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f
  | 6 => exact g
  | 7 => exact h
  | _+8 => omega

private theorem sync (x d : Nat) (h : d<8) : Sync (state d x) ↔ d=1 := by
  have p : ∀ i : Fin 8, Sync (state i.val 0) ↔ i.val=1 := by
    unfold Sync
    decide +kernel
  exact p ⟨d,h⟩

def firstBit (x : Nat) := (sweep x 1).testBit 2
def secondBit (x : Nat) := (sweep x 1).testBit 3
def result (x : Nat) := nand (firstBit x) (secondBit x)
def gap (b : Bool) := if b then 8 else 16
def answer (u : Row) := nand (u 3) (u 4)

abbrev Active (x : Nat) := Ready x ∧ enable x=true

variable {x : Nat}

private theorem values (r : Ready x) :
    (sweep x 1).testBit 0=(!enable x) ∧
    (enable x=true → (sweep x 1).testBit 1=false ∧ enable (Quick.next x)=result x) := by
  rw [r.update]
  unfold result firstBit secondBit
  simp only [sweep,Watched.tick_zero,Watched.tick_next,r.1,clock,enable,operand,nand]
  generalize x.testBit 0=q
  generalize x.testBit 2=a
  generalize x.testBit 3=b
  generalize x.testBit 4=c
  cases q <;> cases a <;> cases b <;> cases c <;> decide

theorem timing (r : Ready x) (t : Nat) :
    clocked.fires (run (row x) t) ↔ t%8=1 ∧ enable (word x (t/8))=true := by
  have p := r.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at p
  rw [fires,p,sync _ _ (by omega),edge]
  exact and_congr_right fun h => by rw [h,(values (r.stable _)).1,Bool.not_eq_false']

theorem update (a : Active x) : enable (Quick.next x)=result x :=
  ((values a.1).2 a.2).2

theorem read (a : Active x) :
    let u := run (row x) 1
    clocked.fires u ∧ u 2=false ∧ answer u=result x := by
  refine ⟨(timing a.1 1).mpr ⟨rfl,a.2⟩,?_⟩
  rw [a.1.partial _ (by decide)]
  exact ⟨((values a.1).2 a.2).1,rfl⟩

def advance (x : Nat) := if result x then Quick.next x else Quick.next (Quick.next x)
def input (x : Nat) := run (row x) 1

theorem reset (a : Active x) :
    Active (advance x) ∧ run (input x) (gap (result x))=input (advance x) := by
  rw [advance,input,input,←run_add,Nat.add_comm 1,run_add]
  cases e : result x
  · have q := (update a).trans e
    have h : enable (Quick.next (Quick.next x))=true := by
      rw [a.1.next.update,q];rfl
    rw [show gap false=8+8 by rfl,run_add,a.1.pass,a.1.next.pass]
    exact ⟨⟨a.1.next.next,h⟩,rfl⟩
  rw [show gap true=8 by rfl,a.1.pass]
  exact ⟨⟨a.1.next,(update a).trans e⟩,rfl⟩

theorem exact (a : Active x) (t : Nat) (h : t≤gap (result x)) :
    clocked.fires (run (input x) t) ↔ t=0 ∨ t=gap (result x) := by
  constructor
  · rw [input,←run_add,timing a.1]
    rintro ⟨k,p⟩
    cases e : result x
    · rw [e] at h
      change t≤16 at h
      change t=0 ∨ t=16
      by_cases u : t=8
      · rw [u,show (1+8)/8=1 by decide] at p
        exact Bool.noConfusion (p.symm.trans ((update a).trans e))
      omega
    rw [e] at h
    change t≤8 at h
    change t=0 ∨ t=8
    omega
  rintro (rfl|rfl)
  · exact (read a).1
  rw [(reset a).2]
  exact (read (reset a).1).1

def Computes (u : Row) :=
  clocked.fires u ∧ u 2=false ∧ (gate (answer u)).fires (run u 6) ∧
    run u 7 1=answer u ∧ run u 7 2=answer u ∧
    ∀ t, 0<t → t≤gap (answer u) → (clocked.fires (run u t) ↔ t=gap (answer u))

theorem computes (a : Active x) : Computes (input x) := by
  obtain ⟨p,q,v⟩ := read a
  change answer (input x)=result x at v
  refine ⟨p,q,?_⟩
  rw [v]
  refine ⟨?_,?_,?_,?_⟩
  · rw [input,←run_add]
    exact (a.1.gates _ 0 7 (by decide)).mpr ⟨rfl,update a⟩
  · rw [input,←run_add,show 1+7=8 by decide,a.1.pass]
    exact update a
  · rw [input,←run_add,show 1+7=8 by decide,a.1.pass]
    exact a.1.next.1.trans (update a)
  intro t lo hi
  rw [exact a t hi,or_iff_right (by omega)]

def enter (x : Nat) := if enable x then x else Quick.next x

theorem enters (a : Ready x) : Active (enter x) := by
  unfold enter
  cases h : enable x
  · exact ⟨a.next,by change enable (Quick.next x)=true; rw [a.update,h];rfl⟩
  exact ⟨a,h⟩

def Starts (u : Row) (b : Bool) :=
  run u 4 1=b ∧ run u 4 2=b ∧
  (∀ t, t≤gap b-3 → (clocked.fires (run u t) ↔ t=gap b-3)) ∧
  ∃ y, Active y ∧ run u (gap b-3)=input y

theorem fromCapture (h : Safe x) {b : Bool} (p : enable (resume x)=b) :
    Starts (start x) b := by
  have a := h.entry.1
  refine ⟨by rw [a];exact p,by rw [a];exact h.2.1.trans p,?_,enter (resume x),enters h.2,?_⟩
  · intro t l
    by_cases early : t<4
    · rw [fires,h.run_half (by omega),sync _ _ (by omega)]
      have : 4<gap b-3 := by cases b <;> decide
      exact iff_of_false (fun e => by omega) (by omega)
    rw [show t=4+(t-4) by omega,run_add,a,timing h.2]
    cases b
    · change t≤13 at l
      change ((t-4)%8=1 ∧ enable (word (resume x) ((t-4)/8))=true) ↔ 4+(t-4)=13
      constructor
      · rintro ⟨k,v⟩
        by_cases e : t=5
        · rw [e,show (5-4)/8=0 by decide] at v
          exact Bool.noConfusion (v.symm.trans p)
        omega
      intro e
      have q : enable (Quick.next (resume x))=true := by rw [h.2.update,p];rfl
      rw [show t=13 by omega]
      exact ⟨rfl,q⟩
    change t≤5 at l
    change ((t-4)%8=1 ∧ enable (word (resume x) ((t-4)/8))=true) ↔ 4+(t-4)=5
    rw [show (t-4)/8=0 by omega,word,p]
    rw [and_iff_left (Eq.refl true)];omega
  rw [enter,p]
  cases b
  · rw [show gap false-3=4+(8+1) by rfl,run_add,a,run_add,h.2.pass]
    rfl
  rw [show gap true-3=4+1 by rfl,run_add,a];rfl

theorem control (r : Ready x) (p : transfer x=true) :
    Computes (input x) ∧ answer (input x)=row x 4 ∧
    run (input x) 3 2=answer (input x) ∧
    ∀ b, Starts (put (run (input x) 3) b) b := by
  have a : Active x := ⟨r,(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp p).1).1⟩
  have s := r.sends p
  have q : answer (input x)=row x 4 := (read a).2.2.trans ((update a).symm.trans
    (by have g := s.2.2.1;rw [r.pass] at g;exact g))
  refine ⟨computes a,q,by rw [q,input,←run_add];exact s.1,?_⟩
  intro b
  rw [input,←run_add,r.partial 4 (by decide),capture_state]
  obtain ⟨h,k,v⟩ := capture_good r p b
  exact fromCapture (x:=capture (sweep x 4) b) ⟨h,k⟩ v

end Rule30.Quick.Pace

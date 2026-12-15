import Rule30.TwoReachRaceClock

/-!
The five packet states store the full order information available
with ties broken in favor of the first source. State 0 means neither
has halted, 1 and 2 identify the sole finisher, 3 means that both
halted with the second source strictly earlier, and 4 means that
both halted with the first earlier or tied.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five (State packet)
open Barrington (Cycle)
variable {d e : Shape}

def order : Plan := [.left .a,.right .b]

def left (s : State) := (packet s).testBit 5
def right (s : State) := (packet s).testBit 4
def first (s : State) := (packet s).testBit 7
def both (s : State) := !(packet s).testBit 3

theorem gate (s : State) (u v : Bool) :
    (u=true → left s=false) → (v=true → right s=false) →
    let r := apply order u v s
    left r=(left s || u) ∧ right r=(right s || v) ∧
      first r=(first s || (u && !right s)) := by
  decide +revert +kernel

theorem indicators (s : State) :
    both s=(left s && right s) ∧ (s=0 ↔ left s=false ∧ right s=false) ∧
    (s=1 ↔ left s=true ∧ right s=false) ∧ (s=2 ↔ left s=false ∧ right s=true) ∧
    (s=3 ↔ both s=true ∧ first s=false) ∧ (s=4 ↔ both s=true ∧ first s=true) := by
  decide +revert +kernel

variable (x : Job d) (y : Job e)

def win (h : Nat) :=
  (List.range (h+1)).any fun j => x.hit j && !(List.range j).any y.hit

def Leads (h : Nat) :=
  ∃ i, i≤h ∧ x.FirstAt i ∧ ∀ j, j<i → ¬y.FirstAt j

theorem win_iff (h : Nat) : win x y h=true ↔ Leads x y h := by
  simp only [win,Leads,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    Bool.not_eq_true',List.any_eq_false,Job.fire]

theorem win_step (h : Nat) :
    win x y (h+1)=(win x y h || (x.hit (h+1) && !y.done h)) := by
  rw [win,List.range_succ,List.any_append,win,Job.done]
  simp

def status (h : Nat) := trace x y order 0 h

theorem flags (h : Nat) :
    left (status x y h)=x.done h ∧ right (status x y h)=y.done h ∧
      first (status x y h)=win x y h := by
  unfold status
  induction h with
  | zero =>
    have g := gate 0 (x.hit 0) (y.hit 0) (fun _ => rfl) (fun _ => rfl)
    dsimp only at g
    rw [trace,g.1,g.2.1,g.2.2]
    simp [Job.done,win,show List.range 1=[0] by rfl,show left 0=false by rfl,show right 0=false by rfl,show first 0=false by rfl]
  | succ h ih =>
    have g := gate (trace x y order 0 h) (x.hit (h+1)) (y.hit (h+1))
      (fun u => ih.1.trans (x.fresh u)) (fun u => ih.2.1.trans (y.fresh u))
    dsimp only at g
    rw [trace,g.1,g.2.1,g.2.2,ih.1,ih.2.1,ih.2.2,Job.earlier,Job.earlier,win_step]
    exact ⟨rfl,rfl,rfl⟩

theorem joint (h : Nat) : both (status x y h)=(x.done h && y.done h) := by
  rw [(indicators _).1,(flags x y h).1,(flags x y h).2.1]

def atBit (h i : Nat) :=
  run (row x y order 0) (tick d e order h) (origin d e order h+i)

theorem raw (h : Nat) :
    atBit x y h 5=x.done h ∧ atBit x y h 4=y.done h ∧
    atBit x y h 7=win x y h ∧
    (!atBit x y h 3)=(x.done h && y.done h) := by
  have a (i : Nat) (l : i<8) : atBit x y h i=(packet (status x y h)).testBit i :=
    physical x y order 0 h i l
  rw [a 5 (by decide),a 4 (by decide),a 7 (by decide),a 3 (by decide)]
  have z := flags x y h
  exact ⟨z.1,z.2.1,z.2.2,joint x y h⟩

theorem winner (h : Nat) : atBit x y h 7=true ↔ Leads x y h := by
  rw [(raw x y h).2.2.1,win_iff]

theorem together (h : Nat) :
    atBit x y h 3=false ↔ (∃ i, i≤h ∧ x.FirstAt i) ∧ (∃ j, j≤h ∧ y.FirstAt j) := by
  rw [← x.observed,← y.observed,← Bool.and_eq_true,← (raw x y h).2.2.2,Bool.not_eq_true']

theorem halting :
    (∃ h, atBit x y h 3=false) ↔ x.Halts ∧ y.Halts := by
  rw [x.terminal,y.terminal]
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨a,b⟩ := (together x y h).mp v
    exact ⟨⟨h,(x.observed h).mpr a⟩,h,(y.observed h).mpr b⟩
  rintro ⟨⟨i,u⟩,j,v⟩
  obtain ⟨a,l,g⟩ := (x.observed i).mp u
  obtain ⟨b,r,z⟩ := (y.observed j).mp v
  exact ⟨i+j,(together x y _).mpr ⟨⟨a,by omega,g⟩,b,by omega,z⟩⟩

end Rule30.Two.Reach.Race

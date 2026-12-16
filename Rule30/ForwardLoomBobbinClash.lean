import Rule30.ForwardLoomBobbinCompare

/-! A pair of synchronized timers brackets any number of independent
depths. Only the sweep on which the timers expire sees phase four
inside. It writes a permanent 1/2 witness for each late operand,
and restores phase zero before the next comparison. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clash
open HiddenTile.Ivy.Fifo (Word)

/-- The two letters stand for residues 2 and 3. -/
def chunk (b : Bool) : Word :=
  if b then [true,true,false,true,true,true] else [true,false,true,true,true,true]

def wrap (w : Word) := w.flatMap chunk
def nums (w : Word) : Tape := w.map fun b => if b then 3 else 2
def escaped (w : Word) : Tape := w.map fun b => if b then 2 else 1

theorem decode (w : Word) :
    send 0 (nums (wrap w))=⟨0,nums w⟩ ∧
    send 4 (nums (wrap w))=⟨4,escaped w⟩ := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [wrap,List.flatMap_cons,←wrap,nums,List.map_append,←nums,←nums,
        send.append,send.append 4]
    have h : (send 0 (nums (chunk b))).write=0 := by cases b <;> rfl
    have d : (send 4 (nums (chunk b))).write=4 := by cases b <;> rfl
    rw [h,d,ih.1,ih.2]
    cases b <;> exact ⟨rfl,rfl⟩

def timer (k : Nat) : Nat → Word
  | 0 => List.replicate k true
  | n+1 => wrap (timer k n)

def bank (xs : List Nat) : Word := xs.flatMap (timer 5)

/-- Delete spent timers and subtract one from the rest. -/
def tick : List Nat → List Nat
  | [] => []
  | 0::xs => tick xs
  | (i+1)::xs => i::tick xs

theorem paired (xs : List Nat) :
    send 0 (nums (bank xs))=⟨0,nums (bank (tick xs))⟩ ∧
    send 4 (nums (bank xs))=⟨4,escaped (bank (tick xs))⟩ := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    rw [bank,List.flatMap_cons,←bank,nums,List.map_append,←nums,←nums,
        send.append,send.append 4]
    cases i with
    | zero =>
      rw [show send 0 (nums (timer 5 0))=⟨0,[]⟩ from rfl,
          show send 4 (nums (timer 5 0))=⟨4,[]⟩ from rfl]
      exact ih
    | succ i =>
      rw [timer,(decode _).1,(decode _).2,ih.1,ih.2,tick]
      simp only [bank,List.flatMap_cons,pre,nums,escaped,List.map_append,and_self]

def frame (xs : List Nat) (j : Nat) : Word := timer 4 j ++ (bank xs ++ timer 1 j)
def start (xs : List Nat) (j : Nat) := nums (frame xs j)

theorem peel (xs : List Nat) (j : Nat) :
    send 0 (start xs (j+1))=⟨0,start (tick xs) j⟩ := by
  rw [start,frame,timer,timer,nums,List.map_append,List.map_append,←nums,←nums,←nums,
      send.append,(decode _).1,send.append,(paired _).1,(decode _).1]
  simp only [start,frame,nums,List.map_append,pre]

theorem collide (xs : List Nat) :
    send 0 (start xs 0)=⟨0,escaped (bank (tick xs))⟩ := by
  rw [start,frame,nums,List.map_append,List.map_append,←nums,←nums,←nums,
      send.append,show send 0 (nums (timer 4 0))=⟨4,[]⟩ from rfl,
      send.append,(paired _).2,show send 4 (nums (timer 1 0))=⟨0,[]⟩ from rfl]
  simp only [pre,List.append_nil,List.nil_append]

theorem flip (w : Word) :
    send 0 (escaped w)=⟨0,escaped (w.map Bool.not)⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [escaped,List.map_cons,←escaped,send.cons]
    cases b <;> exact congrArg (pre _) ih

def alternate (w : Word) : Nat → Word
  | 0 => w
  | n+1 => (alternate w n).map Bool.not

theorem two (w : Word) (n : Nat) : alternate w (n+2)=alternate w n := by
  rw [alternate,alternate,List.map_map,show Bool.not ∘ Bool.not=id by
    funext b;cases b <;> rfl,List.map_id]

/-- The actual residues of one bracket, including its output after expiry. -/
def cells (xs : List Nat) : Nat → Nat → Tape
  | j,0 => start xs j
  | 0,n+1 => escaped (alternate (bank (tick xs)) n)
  | j+1,n+1 => cells (tick xs) j n

theorem follows (xs : List Nat) (j n : Nat) :
    send 0 (cells xs j n)=⟨0,cells xs j (n+1)⟩ := by
  induction n generalizing xs j with
  | zero => cases j with
    | zero => exact collide xs
    | succ j => rw [cells,cells,cells,peel]
  | succ n ih => cases j with
    | zero => exact flip _
    | succ j => exact ih _ _

def late (xs : List Nat) : Nat → List Nat
  | 0 => tick xs
  | j+1 => late (tick xs) j

theorem expiry (xs : List Nat) (j n : Nat) :
    cells xs j (j+1+n)=escaped (alternate (bank (late xs j)) n) := by
  induction j generalizing xs with
  | zero => rw [Nat.zero_add,Nat.add_comm 1];rfl
  | succ j ih =>
    rw [show j+1+1+n=j+1+n+1 by omega,cells,late,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Clash

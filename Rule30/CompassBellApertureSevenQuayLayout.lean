import Rule30.CompassBellApertureSevenQuayChip

namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (Time Token Tape datum marked parts cells copyTo Via)
open Scan (Line Digit binary bit tag lag)

structure Track (d : Driver) where
  pulse : Nat → Bool
  width : Nat
  positive : 0<width
  flags : Nat → Bool
  shift : ∀ i,width≤i → d.fill (flags i)=flags (i+1)
  issue : ∀ t,d.issue (phase t) (flags (t+1))=pulse (t+1)

abbrev Plan := Track correcting

variable (c : Track driver) (r : Nat) (p : Well.Past) (t x : Nat) (σ : Processor driver)

def flag (i : Nat) := c.flags i

def line : Line := fun i =>
  if i<r then binary (p i) false
  else if i<r+c.width then binary (flag c (t+(r+c.width-i))) true
  else if i=r+c.width then binary (c.pulse t) true
  else info x (i-(r+c.width+1))

def retired (i : Nat) :=
  let z := line c r p t x
  localRule (bit (lag z 2 i)) (bit (lag z 1 i)) (bit (z i))

theorem atClock : line c r p t x (r+c.width)=binary (c.pulse t) true := by
  rw [line,if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem atMask (j : Nat) (h : j<c.width) :
    line c r p t x (r+j)=binary (flag c (t+(c.width-j))) true := by
  rw [line,if_neg (by omega),if_pos (by omega),show r+c.width-(r+j)=c.width-j by omega]

theorem atData (i : Nat) :
    line c r p t x (r+c.width+1+i)=info x i := by
  rw [line,if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem tagged (i : Nat) (l : r≤i) (u : i≤r+c.width) :
    tag (line c r p t x i)=true := by
  rw [line,if_neg (by omega)]
  split
  · exact (Scan.read _ _).2
  rw [if_pos (by omega),(Scan.read _ _).2]

theorem result (i : Nat) :
    Well.result σ (phase t) (line c r p t x) i=
      cell driver σ.gate (phase t) (lag (line c r p t x) 2 i)
        (lag (line c r p t x) 1 i) (line c r p t x i) := rfl

theorem old (y i : Nat) (u : i<r+1) :
    Well.result σ (phase t) (line c r p t x) i=
      [datum (phase (t+1)) (line c (r+1) (retired c r p t x) (t+1) y i)] := by
  have l : tag (lag (line c r p t x) 1 i)=false := by
    rw [lag]
    split
    · rw [line,if_pos (by omega),(Scan.read _ _).2]
    rfl
  rw [result,cell,move]
  simp only [l,Bool.false_eq_true,if_false]
  conv => rhs;rw [line,if_pos u]
  rfl

theorem transport (j : Nat) (h : j<c.width) :
    let z := line c r p t x
    let i := r+1+j
    (if tag (lag z 2 i) then bit (lag z 2 i) else driver.fill (bit (lag z 1 i)))=flag c (t+1+(c.width-j)) := by
  dsimp only
  cases j with
  | zero =>
    have l : tag (lag (line c r p t x) 2 (r+1+0))=false := by
      rw [lag]
      split
      · rw [line,if_pos (by omega),(Scan.read _ _).2]
      rfl
    rw [l,if_neg (by decide),lag,if_pos (by omega),show r+1+0-1=r+0 by omega,
      atMask _ _ _ _ _ 0 c.positive,(Scan.read _ _).1,flag,flag,Nat.sub_zero,c.shift _ (by omega),
      show t+c.width+1=t+1+c.width by omega]
  | succ j =>
    rw [lag,if_pos (show 2≤r+1+(j+1) by omega),show r+1+(j+1)-2=r+j by omega,atMask _ _ _ _ _ _ (by omega),
      (Scan.read _ _).2,(Scan.read _ _).1,if_pos rfl,show t+1+(c.width-(j+1))=t+(c.width-j) by omega]

theorem propagate (j : Nat) (u : j<c.width) :
    Well.result σ (phase t) (line c r p t x) (r+1+j)=
      [datum (phase (t+1)) (binary (flag c (t+1+(c.width-j))) true)] := by
  have l : tag (lag (line c r p t x) 1 (r+1+j))=true := by
    rw [lag,if_pos (by omega),tagged _ _ _ _ _ _ (by omega) (by omega)]
  have f := tagged c r p t x (r+1+j) (by omega) (by omega)
  rw [result,cell]
  simp only [l,f,move,if_true]
  rw [transport _ _ _ _ _ _ u]

theorem send :
    Well.result σ (phase t) (line c r p t x) (r+c.width+1)=
      [datum (phase (t+1)) (binary (c.pulse (t+1)) true)] := by
  have h := c.positive
  rw [result,lag,lag,if_pos (by omega),if_pos (by omega),
    show r+c.width+1-1=r+c.width by omega,atClock,
    show r+c.width+1-2=r+(c.width-1) by omega,atMask _ _ _ _ _ _ (by omega),
    show line c r p t x (r+c.width+1)=info x 0 from atData _ _ _ _ _ 0]
  have u : tag (info x 0)=false := (Scan.read _ _).2
  simp only [cell,(Scan.read _ _).2,(Scan.read _ _).1,u,Bool.false_eq_true,if_false,
    if_true,move,flag,show c.width-(c.width-1)=1 by omega,c.issue]


theorem west (y : Nat) :
    parts (r+1+c.width+1) (Well.result σ (phase t) (line c r p t x)) =
      cells (r+1+c.width+1) (fun i =>
        datum (phase (t+1)) (line c (r+1) (retired c r p t x) (t+1) y i)) := by
  apply Well.congr
  intro i u
  dsimp only
  by_cases l : i<r+1
  · exact old _ _ _ _ _ _ _ _ l
  by_cases m : i<r+1+c.width
  · obtain ⟨j,rfl⟩ : ∃ j,i=r+1+j := ⟨i-(r+1),by omega⟩
    rw [propagate _ _ _ _ _ _ _ (by omega),atMask _ _ _ _ _ _ (by omega)]
  rw [show i=r+1+c.width by omega,atClock,show r+1+c.width=r+c.width+1 by omega,send]

end Rule30.Watched.Control.Seven.Edge.Quay

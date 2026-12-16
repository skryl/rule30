import Rule30.PentaTollEastStrikeGridFifoSerial

/-! A finite-state sweep on binary words. The only elementary operations
are adding two constant end words and replacing each triple by one bit.
The middle of the cone is rebuilt by FIFO consumption and appending. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Window
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 750

def ends (left right : Word) : Machine where
  Q := Bool
  memory := bit
  start := false
  pull _ _ := true
  send q b := if q then [b] else left++[b]
  flush q := if q then right else left++right

theorem addEnds (left right w : Word) : (ends left right).step w=left++w++right := by
  have u (v : Word) : (ends left right).sweep true v=v++right := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [Machine.read]
      exact congrArg (List.cons a) ih
  cases w with
  | nil => rw [List.append_nil];rfl
  | cons b w =>
    rw [Machine.step,Machine.read]
    change (left++[b])++(ends left right).sweep true w=_
    rw [u,List.append_assoc,List.append_assoc]
    rfl

def localBit (a b c : Bool) := a ^^ (b || c)

def reduce : Word → Word
  | a::b::c::w => localBit a b c::reduce (b::c::w)
  | _ => []

def triple : Machine where
  Q := Option Bool × Option Bool
  memory := saved.pair saved
  start := (none,none)
  pull q b := (q.2,some b)
  send q c := match q with
    | (some a,some b) => [localBit a b c]
    | _ => []
  flush _ := []

theorem fed (a b : Bool) (w : Word) :
    triple.sweep (some a,some b) w=reduce (a::b::w) := by
  induction w generalizing a b with
  | nil => rfl
  | cons c w ih =>
    rw [Machine.read,reduce]
    exact congrArg (List.cons (localBit a b c)) (ih b c)

theorem reduced (w : Word) : triple.step w=reduce w := by
  rcases w with _|⟨a,_|⟨b,w⟩⟩
  · rfl
  · rfl
  exact fed _ _ _

def runQ : Nat → Word → Word
  | 0,w => w
  | n+1,w => runQ n (reduce w)

def repeatQ (n : Nat) := chain (List.replicate n triple)
def pass (left : Word) : Machine :=
  (ends left (List.replicate (2*left.length) false)).thenDo (repeatQ left.length)

theorem stream (n : Nat) (w : Word) : (repeatQ n).step w=runQ n w := by
  induction n generalizing w with
  | zero => exact idle _
  | succ n ih =>
    rw [repeatQ,List.replicate_succ,linked,reduced,runQ]
    exact ih _

theorem execute (left w : Word) : (pass left).step w=
    runQ left.length (left++w++List.replicate (2*left.length) false) := by
  rw [pass,Machine.composed,addEnds,stream]

theorem bits (n : Nat) : (repeatQ n).memory.width=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatQ,List.replicate_succ,chain]
    change 4+(repeatQ n).memory.width=_
    rw [ih]
    omega

theorem width (left : Word) : (pass left).memory.width=1+4*left.length := by
  change 1+(repeatQ left.length).memory.width=_
  rw [bits]

theorem shrink (w : Word) : (reduce w).length=w.length-2 := by
  induction w using reduce.induct with
  | case1 a b c w ih =>
    rw [reduce,List.length_cons,ih]
    simp
  | case2 w u =>
    rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
    · rfl
    · rfl
    · rfl
    exact False.elim (u a b c w rfl)

theorem size (n : Nat) (w : Word) : (runQ n w).length=w.length-2*n := by
  induction n generalizing w with
  | zero => simp [runQ]
  | succ n ih =>
    rw [runQ,ih,shrink]
    omega

theorem expands (left w : Word) : ((pass left).step w).length=w.length+left.length := by
  rw [execute,size,List.length_append,List.length_append,List.length_replicate]
  omega

def Slice (x : Row) (r : Int) (w : Word) :=
  ∀i : Nat,∀h : i<w.length,x (r+i)=w[i]

variable {x : Row} {r : Int} {w v : Word}

theorem tail {b : Bool} (h : Slice x r (b::w)) : Slice x (r+1) w := by
  intro i l
  rw [show r+1+↑i=r+↑(i+1:Nat) by omega,h (i+1) (by simpa using l),List.getElem_cons_succ]

theorem Slice.join (h : Slice x r w) (g : Slice x (r+w.length) v) : Slice x r (w++v) := by
  intro i l
  by_cases a : i<w.length
  · rw [List.getElem_append_left a,h i a]
  rw [List.getElem_append_right (by omega),show r+↑i=r+↑w.length+↑(i-w.length:Nat) by omega,
    g _ (by rw [List.length_append] at l;omega)]

theorem one (h : Slice x r w) : Slice (Rule30.step x) (r+1) (reduce w) := by
  induction w using reduce.induct generalizing r with
  | case1 a b c w ih =>
    rw [reduce]
    intro i l
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,Rule30.step,
        show r+1+↑(0:Nat)-1=r+↑(0:Nat) by omega,show r+1+↑(0:Nat)+1=r+↑(2:Nat) by omega,
        show r+1+↑(0:Nat)=r+↑(1:Nat) by omega,h _ (by simp),h _ (by simp),h _ (by simp)]
      rfl
    | succ i =>
      rw [List.getElem_cons_succ,show r+1+↑(i+1:Nat)=r+1+1+↑i by omega]
      exact ih (tail h) i (by simpa using l)
  | case2 w u =>
    intro i l
    rw [shrink] at l
    have a : w.length≤2 := by
      rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
      · simp
      · simp
      · simp
      exact False.elim (u a b c w rfl)
    omega

theorem all (n : Nat) (h : Slice x r w) : Slice (run x n) (r+n) (runQ n w) := by
  induction n generalizing x r w with
  | zero => simpa only [run,runQ,Int.natCast_zero,Int.add_zero] using h
  | succ n ih =>
    rw [show n+1=1+n by omega,run_add,Nat.add_comm 1,runQ,show r+↑(n+1:Nat)=r+1+↑n by omega]
    exact ih (one h)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Window

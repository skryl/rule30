import Rule30.BobbinLogicTailBoundary

/-! Nine low-only insertions, each triggered by the same finite detector,
divide a population by five and restore the entrance format. Generation
cuts are proof indices. The update rule reads one Boolean at a time. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def unit : Tape := [1,1,2,3,2,2]
def index (j : Nat) : PC := ⟨j%9,by omega⟩
def port (j : Nat) : Digit := [4,4,1,1,0,0,1,1,2,4][j]!
def row : Nat → Tape
  | 0 => rep unit 5
  | j+1 => (send (port j) (row j)).ones
def body (j : Nat) := children (row j)

theorem closed : row 9=unit := by decide +kernel

theorem step (i : PC) :
    send (port i.val) (row i.val)=⟨port i.val,row (i.val+1)⟩ ∧
    port i.val+delta i=port (i.val+1) ∧
    i+1=index (i.val+1) ∧
    check (body i.val)=true := by
  decide +revert +kernel

theorem repeated {p : Digit} {u v : Tape} (a : send p u=⟨p,v⟩) (n : Nat) :
    send p (rep u n)=⟨p,rep v n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,send.append,a];change pre v (send p (rep u n))=_;rw [ih];rfl

theorem batches (u : Tape) (n : Nat) :
    children (rep u n)=copies (children u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,show children (u++rep u n)=children u++children (rep u n) by
      simp [children],ih,copies]

abbrev Machine := Control × Word
def period (x : Machine) := run x x.2.length
def after (x : Machine) : Nat → Machine
  | 0 => x
  | j+1 => period (after x j)
def time (x : Machine) : Nat → Nat
  | 0 => 0
  | j+1 => time x j+(after x j).2.length

theorem run.add (x : Machine) (m n : Nat) : run x (m+n)=run (run x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,run]
  | succ m ih => rw [Nat.succ_add,run,ih];rfl

theorem date (x : Machine) (j : Nat) : run x (time x j)=after x j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [time,run.add,ih];rfl

theorem after.add (x : Machine) (m n : Nat) : after x (m+n)=after (after x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,after,ih];rfl

structure At (x : Machine) (i : PC) (s : State) : Prop where
  age : x.1.age=10
  pc : x.1.pc=i
  payload : scan x.1.pos x.2=s
  armed : Armed x.2

def Ready (x : Machine) (n : Nat) := At x 0 ⟨4,rep unit n⟩
def answer (i : PC) (s : State) : Machine :=
  (⟨s.write,10,i+1⟩,children s.ones++lows (delta i))

theorem At.fires {x : Machine} {i : PC} {s : State} (h : At x i s) :
    period x=answer i s := by
  obtain ⟨⟨p,z,k⟩,w⟩ := x
  obtain ⟨a,b,c,d⟩ := h
  change z=10 at a
  change k=i at b
  subst z k
  rw [←c]
  exact release d p i

theorem view (i : PC) (s : State) :
    scan (answer i s).1.pos (answer i s).2=⟨(turn s).write+delta i,(turn s).ones⟩ := by
  simp only [answer,scan.append,close,pre,List.append_nil,turn,send]

theorem progress {x : Machine} {n : Nat} (hn : 0<n) {j : Nat} (hj : j<9)
    (h : At x (index j) ⟨port j,rep (row j) n⟩) :
    At (period x) (index (j+1)) ⟨port (j+1),rep (row (j+1)) n⟩ := by
  let i : PC := ⟨j,hj⟩
  have e : index j=i := Fin.ext (Nat.mod_eq_of_lt hj)
  rw [e] at h
  obtain ⟨a,b,c,d⟩ := step i
  change send (port j) (row j)=⟨port j,row (j+1)⟩ at a
  change port j+delta i=port (j+1) at b
  rw [h.fires]
  refine ⟨rfl,c,?_,?_⟩
  · rw [view]
    simp only [turn,repeated a,b]
  · exact ⟨copies (body j) n,delta i,(checked d).repeat hn,
      congrArg (· ++ lows (delta i)) (batches (row j) n)⟩

theorem divide {x : Machine} {n : Nat} (hn : 0<n) (h : Ready x (5*n)) :
    Ready (after x 9) n := by
  have s (j : Nat) (hj : j≤9) :
      At (after x j) (index j) ⟨port j,rep (row j) n⟩ := by
    induction j with
    | zero => unfold Ready at h;rw [rep.mul] at h;exact h
    | succ j ih => exact progress hn (by omega) (ih (by omega))
  have b := s 9 (by decide)
  rw [closed] at b
  exact b

theorem rounds {x : Machine} {n : Nat} (hn : 0<n) (k : Nat)
    (h : Ready x (5^k*n)) : Ready (after x (9*k)) n := by
  induction k generalizing n with
  | zero => simpa [after] using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    rw [Nat.mul_succ,after.add]
    exact divide hn (ih (by omega) h)

def packet := Energy.literal 0 unit
def seed (n : Nat) : Machine := (⟨0,10,0⟩,copies packet n++lows 4)

theorem packets (n : Nat) : copies packet n=Energy.literal 0 (rep unit n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,ih,rep]
    simp [packet,Energy.literal]

theorem loaded (n : Nat) (hn : 0<n) : Ready (seed n) n := by
  refine ⟨rfl,rfl,?_,⟨copies packet n,4,(checked (w:=packet) (by decide +kernel)).repeat hn,rfl⟩⟩
  simp only [seed,scan.append,packets,Energy.install,close,pre,List.append_nil]
  rfl

theorem population (k n : Nat) (hn : 0<n) :
    let x := seed (5^k*n)
    Ready (run x (time x (9*k))) n := by
  dsimp only
  rw [date]
  exact rounds hn k (loaded _ (Nat.mul_pos (Nat.pow_pos (by decide)) hn))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary

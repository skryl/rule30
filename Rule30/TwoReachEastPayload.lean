import Rule30.TwoReachEastArchive

/-!
The archive can be programmed independently of the five-state answer.
A prefix of n+5 serial slots writes any prescribed n bits and sets
any prescribed state before running an arbitrary serial program.
Only the length of the subsequent program enters the prefix. The
alarm is the stationary all-time detector with the uniform guard.
-/
namespace Rule30.Two.Reach.East.Archive
open Feedback.Five
open Recurrent (translate)

def tailCode (s r : State) : Nat :=
  [31,7,17,15,3, 11,31,23,5,15, 15,3,16,11,31, 9,15,19,31,7, 23,5,31,7,1][5*s.val+r.val]!

def suffix (s r : State) := List.ofFn fun i : Fin 5 => (tailCode s r).testBit i.val

theorem reaches (s r : State) : eval (suffix s r) s=r := by decide +revert +kernel

def initial (s : State) : Row := fun i =>
  if i<8 then (packet s).testBit i.toNat else false

def goal (n t : Nat) (data : Nat → Bool) : Row := fun i =>
  data ((39*(n:Int)+t-1-i).toNat/57)

theorem goal_at (n t : Nat) (data : Nat → Bool) (j : Nat) :
    goal n t data (site n t j)=data j := by
  unfold goal site
  congr 1
  omega

def bits (s : State) (n t : Nat) (data : Nat → Bool) :=
  read (initial s) (goal n (195+t) data) (195+t) n

def payload (s r : State) (n t : Nat) (data : Nat → Bool) :=
  let u := bits s n t data
  u ++ suffix (eval u s) r

theorem bits_length (s : State) (n t : Nat) (data : Nat → Bool) :
    (bits s n t data).length=n := read_length _ _ _ _

theorem length (s r : State) (n t : Nat) (data : Nat → Bool) :
    (payload s r n t data).length=n+5 := by
  unfold payload
  dsimp only
  rw [List.length_append,bits_length,suffix,List.length_ofFn]

theorem result (s r : State) (n t : Nat) (data : Nat → Bool) :
    eval (payload s r n t data) s=r := by
  unfold payload
  dsimp only
  rw [compose,reaches]

def bundle (s r : State) (n t : Nat) (data : Nat → Bool) (p : List Bool) :=
  payload s r n (39*p.length+t) data ++ p

theorem size (s r : State) (n t : Nat) (data : Nat → Bool) (p : List Bool) :
    (bundle s r n t data p).length=n+5+p.length := by
  rw [bundle,List.length_append,length]

def address (n m t j : Nat) : Int :=
  site n (195+(39*m+t)) j + 6*↑(turns (n+5+m)+delay (n+5+m):Nat)

theorem disjoint (n m t j : Nat) (h : j<n) : 72<address n m t j := by
  unfold address site turns delay
  omega

theorem raw (s r : State) (n t : Nat) (data : Nat → Bool) (p : List Bool)
    (j : Nat) (h : j<n) :
    run (board (bundle s r n t data p) s) (39*(n+5+p.length)+t)
      (address n p.length t j)=data j := by
  let w := bundle s r n t data p
  let d := delay (n+5+p.length)
  let u := bits s n (39*p.length+t) data
  let b := suffix (eval u s) r ++ p
  let y := Seal.tape (Recurrent.Line.clock d Feedback.Wall.stripe)
  have a : Match (Feedback.Five.seed w d s) (initial s) := by
    intro i e
    rw [Feedback.Five.seed,if_neg (by omega),initial]
  have v := start w d s
  have g : Live (Feedback.Five.seed w d s) u (load b y) s := by
    have f : load w y=load u (load b y) := by
      rw [show w=u++b by unfold w bundle payload b u;dsimp only;rw [List.append_assoc]]
      exact Dwell.append u b y
    exact ⟨v.base.trans (by rw [show Seal.tape (Recurrent.Line.clock d Feedback.Wall.stripe)=y by rfl,f]
                            exact fun _ _ => rfl),v.data⟩
  have ans := program (initial s) (goal n (195+(39*p.length+t)) data) (195+(39*p.length+t)) n a g j h
  rw [goal_at] at ans
  unfold board placed Feedback.Wall.place
  rw [size,translate,address,Int.add_sub_cancel,
    show 39*(n+5+p.length)+t=39*n+(195+(39*p.length+t)) by omega]
  exact ans

theorem alarm (s r : State) (n t : Nat) (data : Nat → Bool) (p : List Bool) (k : Nat) :
    detector.fires (run (board (bundle s r n t data p) s) k) ↔
      k=date (n+5+p.length) ∧ eval p r=0 := by
  rw [pulse,size,bundle,compose,result]

def wait (n m : Nat) := date (n+5+m)-39*(n+5+m)

/-- Simultaneous observation at the single possible alarm tick.
The payload and the program may be varied independently. -/
theorem simultaneous (s r : State) (n : Nat) (data : Nat → Bool) (p : List Bool) :
    let t := wait n p.length
    let x := board (bundle s r n t data p) s
    (∀ j : Nat, j<n → run x (date (n+5+p.length)) (address n p.length t j)=data j) ∧
    ∀ k : Nat, detector.fires (run x k) ↔ k=date (n+5+p.length) ∧ eval p r=0 := by
  intro t x
  refine ⟨?_,alarm s r n t data p⟩
  intro j l
  have v := raw s r n t data p j l
  rw [show 39*(n+5+p.length)+t=date (n+5+p.length) by unfold t wait date delay turns;omega] at v
  exact v

end Rule30.Two.Reach.East.Archive

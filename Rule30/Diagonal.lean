import Rule30.Commands

/-!
One fixed invertible sequential transducer, with three effective
carry states and four symbols. Start it on a finite word followed by
0022 repeated (digits are 2a+b). Read its nth iterate at digit n.
This and the neighboring digits give exact stationary measurements of
Rule 30 between two fixed periodic tails.
-/
namespace Rule30.Diagonal
open Carrier Commands

abbrev Digit := Bool × Bool
abbrev Tape := Nat → Digit

def zero : Digit := (false,false)
def value (x : Digit) := 2*x.1.toNat + x.2.toNat

/-- The old carry chooses a permutation of the input digit.
The output digit becomes the new carry. -/
def send (u q : Digit) : Digit :=
  (localRule u.1 u.2 q.1,localRule u.2 q.1 q.2)

/-- On digits 0..3, the permutations are -x, x+1, and -x-1 mod 4. -/
theorem table (u q : Digit) :
    value (send u q) =
      if q.1 then 3 - value u else
        if q.2 then (value u + 1)%4 else (4 - value u)%4 := by
  rcases u with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def turn (u : Tape) : Tape
  | 0 => send (u 0) zero
  | t+1 => send (u (t+1)) (turn u t)

def takeBack (v q : Digit) : Digit :=
  let b := localRule v.2 q.1 q.2
  (localRule v.1 b q.1,b)

def undo (v : Tape) : Tape
  | 0 => takeBack (v 0) zero
  | t+1 => takeBack (v (t+1)) (v t)

theorem inverse (u : Tape) : undo (turn u) = u ∧ turn (undo u) = u := by
  have left (a q : Digit) : takeBack (send a q) q = a := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  have right (a q : Digit) : send (takeBack a q) q = a := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  constructor
  · funext t
    cases t with
    | zero => exact left _ _
    | succ t => exact left _ _
  · funext t
    induction t with
    | zero => exact right _ _
    | succ t ih => rw [turn,undo,ih,right]

def powers (u : Tape) : Nat → Tape
  | 0 => u
  | n+1 => turn (powers u n)

def initial (w : List Digit) (t : Nat) : Digit :=
  w[t]?.getD (decide (2 ≤ t%4),false)

def pairAt (x : Row) (n : Nat) : Tape := fun t =>
  (ray x (n+t) (2*↑n-1), ray x (n+t) (2*↑n))

variable {x : Row} {s : Nat}

private theorem label (t : Nat) :
    (ray background t (-1),ray background t 0) = (decide (2 ≤ t%4),false) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases low : t < 4
    · exact (show ∀ i : Fin 4, (ray background i.val (-1),ray background i.val 0) =
        (decide (2 ≤ i.val%4),false) by decide +kernel) ⟨t,low⟩
    rw [show t=4+(t-4) by omega,Carrier.add,cycle,ih (t-4) (by omega),
      show (4+(t-4))%4=(t-4)%4 by omega]

theorem load (qs : List Digit) (h : Agree 0 x (program qs s)) (t : Nat) :
    (ray x t (-1),ray x t 0) = qs[t]?.getD (decide (2 ≤ (s+t)%4),false) := by
  induction qs generalizing x s t with
  | nil =>
    rw [program] at h
    rw [h.after t _ (by decide),h.after t _ (by decide),← Carrier.add,label]
    rfl
  | cons q qs ih =>
    rw [program] at h
    cases t with
    | zero =>
      have e : Commands.pair x 0 = q := by
        rw [show Commands.pair x 0 = Commands.pair (Commands.undo q (program qs (s+1))) 0 by
          unfold Commands.pair; rw [h _ (by decide),h _ (by decide)],Commands.prepared,back]
      simpa [ray,run,Commands.pair] using e
    | succ t =>
      have next : Agree 0 (ray x 1) (program qs (s+1)) :=
        fun j hj => (h.after 1 j hj).trans (advance_undo q _ j hj)
      rw [show t+1=1+t by omega,Carrier.add,ih next,
        show s+1+t=s+(1+t) by omega,show 1+t=t+1 by omega]
      rfl

def Blank (x : Row) := ∀ i > 0, x i = false

theorem Blank.leading (h : Blank x) (t : Nat) (i : Int) (hi : 2*↑t < i) :
    ray x t i = false := by
  induction t generalizing i with
  | zero => simpa [ray,run] using h i (by omega)
  | succ t ih => rw [advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

theorem Blank.advance (h : Blank x) (n : Nat) : pairAt x (n+1) = turn (pairAt x n) := by
  funext t
  have step (k : Nat) :
      pairAt x (n+1) k = send (pairAt x n k)
        (ray x (n+k) (2*↑n+1),ray x (n+k) (2*↑n+2)) := by
    simp only [pairAt,send,show n+1+k=n+k+1 by omega,
      show 2*(↑(n+1):Int)-1=2*↑n+1 by omega,show 2*(↑(n+1):Int)=2*↑n+2 by omega,
      Carrier.advance,show 2*(n:Int)+1-2=2*↑n-1 by omega,
      show 2*(n:Int)+2-1=2*↑n+1 by omega,Int.add_sub_cancel]
  induction t with
  | zero => rw [step,Nat.add_zero,h.leading _ _ (by omega),h.leading _ _ (by omega),turn];rfl
  | succ t ih =>
    rw [step,turn,← ih]
    have e : pairAt x (n+1) t =
        (ray x (n+(t+1)) (2*↑n+1),ray x (n+(t+1)) (2*↑n+2)) := by
      simp only [pairAt,show n+1+t=n+(t+1) by omega,
        show 2*(↑(n+1):Int)-1=2*↑n+1 by omega,show 2*(↑(n+1):Int)=2*↑n+2 by omega,show 2*(n:Int)+2-1=2*n+1 by omega]
    rw [e]

theorem spaceTime {qs : List Digit} (left : Agree 0 x (program qs 0)) (right : Blank x)
    (n t : Nat) : powers (initial qs) n t =
      (run x (n+t) (↑n-t-1),run x (n+t) (↑n-t)) := by
  have all (k : Nat) : powers (initial qs) k = pairAt x k := by
    induction k with
    | zero =>
      funext i
      simpa [powers,pairAt,initial] using (load qs left i).symm
    | succ k ih => rw [powers,ih,right.advance]
  rw [all,pairAt,ray,ray]
  congr 2 <;> omega

variable (ops : List Bool → List Digit)
def encoding := assembly ops (fun _ => [])

theorem blank (w : List Bool) : Blank ((encoding ops).row w) := by
  intro i hi
  simp only [encoding,Encoding.row,assembly,emit_eq,List.length_append,List.length_reverse,
    List.length_ofFn,List.length_nil]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

theorem even (w : List Bool) (n : Nat) :
    run ((encoding ops).row w) (2*n) 0 = (powers (initial (ops w)) n n).2 := by
  rw [spaceTime (assembly_left _ _ _) (blank ops w)]
  simp [Nat.two_mul,encoding]

theorem odd (w : List Bool) (n : Nat) :
    run ((encoding ops).row w) (2*n+1) 0 = (powers (initial (ops w)) (n+1) n).1 := by
  rw [spaceTime (assembly_left _ _ _) (blank ops w)]
  simp [encoding,show (n:Int)+1-n-1=0 by omega,show n+1+n=2*n+1 by omega]

/-- Stationary site j at physical time t, evaluated in the transducer. -/
def read (u : Tape) (t j : Nat) : Bool :=
  if t < j then false else
    let n := (t+j+1)/2
    let d := powers u n (t-n)
    if (t+j)%2 = 0 then d.2 else d.1

theorem stationary (w : List Bool) (t j : Nat) :
    run ((encoding ops).row w) t j = read (initial (ops w)) t j := by
  rw [read]
  split
  · rename_i small
    have e := (blank ops w).leading t (j+t) (by omega)
    simpa [ray] using e
  rename_i big
  dsimp only
  rw [spaceTime (assembly_left _ _ _) (blank ops w)]
  split <;> dsimp only <;> congr 1 <;> omega

/-- A fixed finite alarm can be tested on neighboring transducer digits
without unbounded external computation, or a time-dependent decoder. -/
def fires (u : Tape) (s : Nat) (marker : List Bool) :=
  ∃ t, ∀ j : Fin marker.length, read u t (s+j.val) = marker.get j

theorem detector (w : List Bool) (s : Nat) (marker : List Bool) (nz : marker ≠ []) :
    (Detector.mk s marker nz).eventually ((encoding ops).row w) ↔
      fires (initial (ops w)) s marker := by
  simp only [Detector.eventually,Detector.fires,fires,← stationary ops w,Int.natCast_add]

end Rule30.Diagonal

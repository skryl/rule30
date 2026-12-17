import Rule30.TrackQuorumBankCross
import Rule30.TrackQuorumPhase
import Rule30.TrackPairReadAlgebra

/-! Although exactness is assumed on finite western edits, the inputs
whose memories must differ are the *unmodified* Queue installations.
One fixed date per prefix length distinguishes all Queue prefixes.
The date has no claimed linear bound in that length. -/
namespace Rule30.TrackQuorum.Bank.Cost
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open Phase (bit cycle distinguish periodic)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def board (p : CTS.Program) (w : Word) := (Queue.code p).row w

def date (p : CTS.Program) (n : Nat) := (1-(Queue.panel p).tap (3*n)).toNat

theorem legal (p : CTS.Program) (w v : Word) : West (board p w) (board p v) := by
  refine ⟨2*(Queue.stamp p w+Queue.stamp p v)+1,fun i h => ?_⟩
  rcases h with b|b
  · rw [board,board,Queue.encoded,Queue.encoded,
      Queue.outside _ _ _ (.inl (by unfold Queue.start;omega)),
      Queue.outside _ _ _ (.inl (by unfold Queue.start;omega))]
  rw [board,board,show i=↑(i-1).toNat+1 by omega,reset,reset]

theorem tick (p : CTS.Program) (n : Nat) :
    (date p n:Int)+(Queue.panel p).tap (3*n)=1 := by
  have a := TrackQuorum.bound p (3*n)
  unfold date
  omega

theorem phaseAt (p : CTS.Program) (w : Word) (n d : Nat)
    (l : date p n≤(Queue.panel p).P*d) :
    frame (run (board p w) (date p n)) ((Queue.panel p).P*d-date p n) 1=
      bit (Queue.panel p) (3*n) (Queue.launch 0 w+d) := by
  let q := Queue.panel p
  have a := tick p n
  rw [frame,←run_add,Nat.add_sub_of_le l,
    show (1:Int)+↑((Queue.panel p).P*d-date p n:Nat)=
      (Queue.panel p).tap (3*n)+↑((Queue.panel p).P*d) by omega,
    board,Queue.encoded,Queue.install,Queue.Panel.deck]
  exact congrFun (q.clock (Queue.launch 0 w) d) _

theorem phaseLater (p : CTS.Program) (w : Word) (n d : Nat) :
    let t := date p n
    let q := Queue.panel p
    frame (run (board p w) t) (q.P*(d+cycle (3*n)*t)-t) 1=
      bit q (3*n) (Queue.launch 0 w+d) := by
  dsimp only
  have a := Nat.le_mul_of_pos_left (date p n) (Phase.positive (3*n))
  have b : 0<(Queue.panel p).P := (Queue.panel p).e.positive _
  rw [phaseAt p w n _ (Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ b)),
    ←Nat.add_assoc,periodic]

theorem short (w : Word) (n : Nat) (h : w.length≤n) : Queue.launch 0 w<cycle (3*n) := by
  have l := (Queue.range 0 w).2
  rw [Queue.limit,Nat.zero_add] at l
  exact Nat.lt_of_le_of_lt (Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega : 3*w.length≤3*n)))
    (by rw [cycle,Nat.pow_succ];have := Nat.two_pow_pos (3*n);omega)

theorem residue (w : Word) (n : Nat) :
    Queue.launch 0 w%cycle (3*n)=Queue.launch 0 (w.take n) := by
  by_cases l : w.length≤n
  · rw [List.take_of_length_le l,Nat.mod_eq_of_lt (short w n l)]
  have b : (w.take n).length=n := by rw [List.length_take];omega
  have e := age (w.take n) (u:=w.drop n) (d:=1)
    (show Queue.body (w.drop n)=2^1*(Queue.body (w.drop n)/2) from (Queue.twice _).symm)
  rw [List.take_append_drop,b] at e
  rw [e,cycle,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (short _ n (by omega))

variable {α : Type} {m : Meter α} {p : CTS.Program} {w v z : Word} {n lag : Nat}

theorem recover (h : Exact m (board p z) lag)
    (a : memory m (board p w) (date p n)=memory m (board p v) (date p n)) :
    w.take n=v.take n := by
  have d := (distinguish (Queue.panel p) (3*n) (Queue.launch 0 w) (Queue.launch 0 v)).mp
    fun i _ => (phaseLater p w n i).symm.trans
      ((ray h (legal p z w) (legal p z v) a _).trans (phaseLater p v n i))
  rw [residue,residue,Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at d
  exact TrackPairRead.digit _ _ (by omega)

def letter (n k : Nat) : Word := List.ofFn fun i : Fin n => k.testBit i.val

theorem readable (n a b : Nat) (x : a<2^n) (y : b<2^n)
    (e : letter n a=letter n b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<n
  · have c := congrArg (fun v : Word => v[i]?) e
    simpa [letter,List.getElem?_eq_getElem,h] using c
  have l := Nat.pow_le_pow_right (by decide : 0<2) (show n≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x l),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y l)]

theorem exponential (h : Exact m (board p z) lag) (n : Nat) (pool : List α)
    (c : ∀w : Word,w.length=n → memory m (board p w) (date p n)∈pool) :
    2^n≤pool.length := by
  classical
  by_cases k : 2^n≤pool.length
  · exact k
  have l (i : Nat) : (letter n i).length=n := List.length_ofFn
  obtain ⟨i,j,d,b,r⟩ := DFA.Predict.duplicate
    (fun i => memory m (board p (letter n i)) (date p n))
    (by omega : pool.length≤2^n-1) (fun i _ => c _ (l i))
  have e := recover h r
  rw [List.take_of_length_le (by rw [l];omega),List.take_of_length_le (by rw [l];omega)] at e
  have t := readable n i j (by omega) (by omega) e
  omega

end Rule30.TrackQuorum.Bank.Cost

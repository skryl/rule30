import Rule30.PentaTollSwiftWakeThirdCausal

/-!
At one input-independent sequence of dates, three raw moving
digits decrement forever on every allowed initial row. The
same row has an unbounded bank of exact clock periods and the
stationary first-zero report. The counter itself is modulo eight.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2800000

def raw (n : Nat) (x : Row) (t : Nat) (j : Int) := run (board x n) t (place n t j)

def time (m : Nat) := 16847656+5*m

variable {x : Row} {b c : Bool}

theorem Initial.bank (g : Initial x b c) : Nonempty (Ring.Bank x (clock 16 20)) := by
  obtain ⟨w,p,q,h,l⟩ := Adder.launch b c
  have u : Launch x 16 20 :=
    ⟨fun i a => (g i (by omega)).trans (w _ a),p,q,
      fun i a => ((Agree.after g 20) i (by omega)).trans (h _ a),
      ((Agree.after g 20) _ (by decide)).trans l⟩
  exact Ring.bank u.growth rfl

theorem rawEq (n : Nat) (x : Row) (b c : Bool) (s : Nat) :
    raw n x (delay b c+s)=ray (beginAt x b c) s :=
  funext (measured n x b c s)

theorem Initial.count (g : Initial x b c) (n m : Nat) :
    Turn (raw n x) (time m) ∧
      (reg (raw n x) (time m)+m)%8=value b c (mode (beginAt x b c)) := by
  let k := 8+m-Adder.Count.value b c
  have u := bounded b c
  have p : time m=delay b c+beat k := by unfold time beat k delay at *;omega
  have l : 4≤beat k := by unfold beat;omega
  obtain ⟨a,v⟩ := g.counter k
  have h := (answer b c (mode (beginAt x b c))).1
  rw [p]
  constructor
  · dsimp only [Turn,reg] at a ⊢
    rw [show delay b c+beat k-4=delay b c+(beat k-4) by omega,Nat.add_assoc,
      show delay b c+beat k+1=delay b c+(beat k+1) by omega]
    repeat rw [rawEq]
    exact a
  rw [reg,rawEq,←show reg (ray (beginAt x b c)) (beat k)=value
    (ray (beginAt x b c) (beat k) 91) (ray (beginAt x b c) (beat k) 114)
    (ray (beginAt x b c) (beat k) 842465) by rfl]
  simp only [k,delay,value,Adder.Count.value] at u h v ⊢
  omega

theorem Initial.result (g : Initial x b c) (n : Nat) :
    let start := value b c (mode (beginAt x b c))
    Nonempty (Ring.Bank x (clock 16 20)) ∧
    reg (raw n x) (time 0)=start ∧
    (∀ m,Turn (raw n x) (time m) ∧ (reg (raw n x) (time m)+m)%8=start) ∧
    First (run (board x n)) (17690097+40*n+5*start) := by
  have z := (g.count n 0).2
  rw [Nat.add_zero,Nat.mod_eq_of_lt (size _ _)] at z
  exact ⟨g.bank,z,g.count n,g.alarm n⟩

theorem literal (n : Nat) (b c : Bool) (i : Int) :
    let d : Int := offset n
    board (Adder.input b c) n i=(if i=d+3 then true else if i=d+5 then b else
      if i=d+12 then c else if i=d+17 then false else if i=d+19 then true
      else ZeroReturn.GrowingGate.ether i) := by
  have e (j : Int) : (i-↑(offset n)=j)=(i=↑(offset n)+j) := by apply propext;omega
  simp only [board,move,Adder.input,e,ZeroReturn.GrowingGate.ether,
    show (i-↑(offset n))%8=i%8 by unfold offset;omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third

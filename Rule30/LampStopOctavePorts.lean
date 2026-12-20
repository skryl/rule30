import Rule30.LampStopOctavePeriod
import Rule30.TrackSpoolQuotientTapRun

/-!
A complete raw output window at an eight-state boundary. A tap, its
inverse and six permutation commands subtract one modulo eight.
Eight windows emit one pulse per state and restore the input. A
transition follows the windows. Every round takes exactly 184 slots.
-/
namespace Rule30.LampStop.Octave.Stock
open TrackSpool.Quotient (Tap.changed)

abbrev Map := Fin 8 → Fin 8

def rest : List Op := [.s34,.s01,.s12,.s23,.r345,.s56,.s67]
def pulse : List Op := .s34 :: rest
def bank : Nat → List Op
  | 0 => []
  | n+1 => bank n ++ pulse

def round (g : Map) := bank 8 ++ compile g
def seq (g : Nat → Map) : Feed := fun k => ((round (g (k/184)))[k%184]?).getD .idle
def inputBits (i : Fin 8) := [i.val.testBit 2,i.val.testBit 1,i.val.testBit 0]
def Fits (f : Feed) (n : Nat) (u : List Op) := ∀i,∀h:i<u.length,f (n+i)=u[i]

theorem input_ok : ∀i,input (inputBits i)=i := by decide +kernel

theorem pulse_ok : ∀i,execute pulse i=i-1 := by decide +kernel

theorem sizeBank (n : Nat) : (bank n).length=8*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bank,List.length_append,ih,show pulse.length=8 from rfl,Nat.mul_succ]

set_option maxHeartbeats 1800000 in
theorem bank_ok : ∀n i : Fin 8,execute (bank n.val) i=i-n := by decide +kernel

theorem reset : ∀i : Fin 8,execute (bank 8) i=i := by decide +kernel

theorem sizeRound (g : Map) : (round g).length=184 := by
  rw [round,List.length_append,sizeBank,size]

theorem round_ok (g : Map) (i : Fin 8) : execute (round g) i=g i := by
  rw [round,execute_append,reset,correct]

theorem available (g : Nat → Map) (n : Nat) : Fits (seq g) (184*n) (round (g n)) := by
  intro i l
  have b := l
  rw [sizeRound] at b
  rw [seq,Nat.mul_add_mod,Nat.mod_eq_of_lt b,
    show (184*n+i)/184=n by omega,List.getElem?_eq_getElem l]
  rfl

theorem periodic {g : Nat → Map} {n p : Nat} (l : 0<p) (h : ∀i,n≤i → g (i+p)=g i) :
    Repeats (seq g) (184*n) (184*p) := by
  refine ⟨by omega,?_⟩
  intro i b
  rw [seq,seq,show (i+184*p)/184=i/184+p by omega,h _ (by omega),
    show (i+184*p)%184=i%184 by omega]

variable {x : Row} {f : Feed} {n : Nat} {u v : List Op} {op : Op} {j : Int} {i : Fin 8}

theorem Fits.left (h : Fits f n (u++v)) : Fits f n u := by
  intro k l
  rw [h k (by rw [List.length_append];omega),List.getElem_append_left l]

theorem Fits.right (h : Fits f n (u++v)) : Fits f (n+u.length) v := by
  intro k l
  rw [Nat.add_assoc,h _ (by rw [List.length_append];omega),
    List.getElem_append_right (by omega)]
  exact getElem_congr rfl (by omega) _

theorem Fits.first (h : Fits f n (op::u)) : f n=op := h 0 (by simp)

theorem Fits.rest (h : Fits f n (op::u)) : Fits f (n+1) u := by
  intro k l
  rw [show n+1+k=n+(k+1) by omega,h (k+1) (by rw [List.length_cons];omega)]
  rfl

theorem take (h : Fits f n u) (a : At x f n j i) :
    At (run x (3552*u.length)) f (n+u.length) (j-1224*↑u.length) (execute u i) := by
  induction u generalizing x n j i with
  | nil => simpa only [List.length_nil,Nat.mul_zero,run,Nat.add_zero,Int.natCast_zero,
      Int.mul_zero,Int.sub_zero,execute]
  | cons op u ih =>
    have e := a.next
    rw [h.first] at e
    rw [List.length_cons,show 3552*(u.length+1)=3552+3552*u.length by omega,run_add,
      show n+(u.length+1)=n+1+u.length by omega,
      show j-1224*↑(u.length+1:Nat)=j-1224-1224*↑u.length by omega,execute]
    exact ih h.rest e

end Rule30.LampStop.Octave.Stock

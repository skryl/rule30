import Rule30.QueueDialQuintKey

/-! A nonempty Boolean command word can cycle forever on a common ultimately periodic left tail, independently of the initial packet. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

open Rotor.Front.Pulse (eventuallyRepeats half_period)

def copy (u : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => u ++ copy u n

theorem count (u : List Bool) (n : Nat) : (copy u n).length=n*u.length := by
  induction n with
  | zero => simp [copy]
  | succ n ih => rw [copy,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem more (u : List Bool) (n k : Nat) : copy u (n+k)=copy u n++copy u k := by
  induction n with
  | zero => simp [copy]
  | succ n ih => rw [Nat.succ_add,copy,copy,ih,List.append_assoc]

def west (u : List Bool) : Row := fun i =>
  Five.load (copy u (-i).toNat) (fun _ => false) i

theorem initial (u : List Bool) (h : 0<u.length) (n : Nat) :
    Pins (west u) n (Five.load (copy u n) (fun _ => false)) := by
  intro i l hi
  let k := (-i).toNat
  have b : k≤n := by unfold k;omega
  have z : k≤(copy u k).length := by
    rw [count]
    simpa using Nat.mul_le_mul_left k h
  rw [show n=k+(n-k) by omega,more,Five.Dwell.append]
  exact Five.Dwell.fixed (copy u k) _ _ _ (by unfold k at *;omega) hi

theorem cycles (u : List Bool) (h : 0<u.length) : LeftEq (west u) (Five.load u (west u)) := by
  intro i hi
  let n := (-i).toNat
  have f := initial u h (n+1) i (by unfold n;omega) hi
  rw [copy,Five.Dwell.append] at f
  have g := Five.Dwell.preserve u (initial u h n) i (by unfold n;omega) hi
  exact f.trans g.symm

def put (y : Row) (s : Digit) : Row := fun i =>
  if i<0 then y i else (Five.packet s).testBit i.toNat

theorem placed (y : Row) (s : Digit) : Held (put y s) y s := by
  refine ⟨fun i h => if_pos h,?_⟩
  intro i _
  rw [put,if_neg (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem right (y : Row) (s : Digit) (i : Int) (h : 7<i) : put y s i=false := by
  rw [put,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    ((by decide : ∀t:Digit,Five.packet t<2^8) s) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem loaded {s : Digit} (h : 0<u.length) (f : Held x (west u) s) :
    Live x u (west u) s :=
  ⟨fun i l => (f.base i l).trans (cycles u h i l),f.data⟩

theorem periodic (u : List Bool) (h : 0<u.length) : eventuallyRepeats (west u) := by
  let z := put (west u) 0
  have t : eventuallyRepeats z := by
    apply half_period (39*u.length) 0 (57*u.length) (-57*↑u.length) (by omega)
    intro j l
    have p := (loaded h (placed (west u) 0)).finish.base (j+↑(57*u.length:Nat)) (by omega)
    change run z (39*u.length) (j+↑(39*u.length:Nat))=run z 0 (j+↑(57*u.length:Nat)+↑(0:Nat))
    rw [run,Int.natCast_zero,Int.add_zero]
    change run z (13*(3*u.length)) (j+↑(57*u.length:Nat)-6*↑(3*u.length:Nat))=_ at p
    rw [show 13*(3*u.length)=39*u.length by omega,
      show j+↑(57*u.length:Nat)-6*↑(3*u.length:Nat)=j+↑(39*u.length:Nat) by omega] at p
    exact p.trans ((placed (west u) 0).base _ (by omega)).symm
  obtain ⟨d,p,hp,g⟩ := t
  refine ⟨min d 0,p,hp,fun i l => ?_⟩
  exact ((placed (west u) 0).base _ (by omega)).symm.trans
    ((g i (by omega)).trans ((placed (west u) 0).base _ (by omega)))

end Rule30.Penta.Dial.Quint

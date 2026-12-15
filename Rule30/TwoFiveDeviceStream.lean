import Rule30.TwoFiveDevice

/-!
An infinite stream of positive-cost devices, with no bound on
individual job cost. A cell at −j depends on only the first
ceiling(j/19) jobs. No state trajectory is used to build the tape.
-/
namespace Rule30.Two.Feedback.Five.Device
open Recurrent Control Routing.Op

structure Stream where
  op : Nat → Device
  progress : ∀ i, 0<(op i).cost

namespace Stream

def clock (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => p.clock i+(p.op i).cost

def state (p : Stream) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p.op i).action (p.state s i)

def build (p : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => Dense.load (p.op i).tape (p.build (i+1) k)

def tape (p : Stream) (i : Nat) : Row :=
  fun j => p.build i (((-j).toNat+18)/19) j

def input (p : Stream) (s : State) : Row := fun j =>
  if j<0 then p.tape 0 j else if j<8 then (packet s).testBit j.toNat else false

def Ready (p : Stream) (i : Nat) (x : Row) (s : State) := Held x (p.tape i) s

variable {p : Stream} {x : Row} {i n m k : Nat} {s : State}

theorem grows (p : Stream) (l : n≤m) : p.clock n+(m-n)≤p.clock m := by
  induction m with
  | zero => simp [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];omega
    rw [clock]
    have := ih (by omega)
    have := p.progress m
    omega

theorem stable (p : Stream) (i : Nat) (h : k≤m) (g : k≤n) :
    Pins (p.build i m) (19*k) (p.build i n) := by
  induction k generalizing i m n with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [build,build]
        have a : 0<(p.op i).tape.length := p.progress i
        have b := Dense.pins (p.op i).safe (ih (i+1) (by omega : k≤m) (by omega : k≤n))
        exact fun j lo hi => b j (by omega) hi

theorem pins (p : Stream) (i n : Nat) : Pins (p.tape i) (19*n) (p.build i n) := by
  intro j lo hi
  let k := ((-j).toNat+18)/19
  exact p.stable i (Nat.min_le_left k n) (Nat.min_le_right k n) j (by unfold k;omega) hi

theorem supply (p : Stream) (i : Nat) :
    LeftEq (p.tape i) (Dense.load (p.op i).tape (p.tape (i+1))) := by
  intro j hi
  let k := ((-j).toNat+18)/19
  have e := p.pins i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans (Dense.pins (p.op i).safe (p.pins (i+1) k) j (by unfold k;omega) hi).symm

theorem start (p : Stream) (s : State) : p.Ready 0 (p.input s) s := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro j l
  rw [input,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem Ready.live (h : p.Ready i x s) :
    (p.op i).Live x (p.tape (i+1)) s := ⟨h.base.trans (p.supply i),h.data⟩

theorem Ready.next (h : p.Ready i x s) :
    p.Ready (i+1) (frame x (p.op i).cost) ((p.op i).action s) :=
  (p.op i).run h.live

theorem execute (p : Stream) (s : State) (i : Nat) :
    p.Ready i (frame (p.input s) (p.clock i)) (p.state s i) := by
  induction i with
  | zero => rw [clock,state,frame_zero];exact p.start s
  | succ i ih => rw [clock,state,frame_add];exact ih.next

end Stream
end Rule30.Two.Feedback.Five.Device

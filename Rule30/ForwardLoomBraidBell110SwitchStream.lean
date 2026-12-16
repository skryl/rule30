import Rule30.ForwardLoomBraidBell110SwitchRound

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

abbrev Feed := Nat → Cmd

theorem fixedSame {x y : Row} {i : Int} (l : i<0)
    (h : ∀k,i+69893≤k → k<0 → x k=y k) : fixed x i=fixed y i := by
  apply Twig.opSame Bell110.safeReceive l
  intro a p q
  apply Twig.opSame safeOut q
  intro b r s
  apply issueSame (lift previous) s
  intro c t u
  change i+↑(31:Nat)≤a at p
  change a+↑(28:Nat)≤b at r
  exact h _ (by omega) u

theorem tapeSame {x y : Row} {i : Int} (o : Cmd) (l : i<0)
    (h : ∀k,i+69936≤k → k<0 → x k=y k) : tape o x i=tape o y i := by
  apply fixedSame l
  intro a p q
  apply Twig.opSame (safe o) q
  intro b r s
  apply Twig.opSame Bell110.safeSend s
  intro c t u
  have w : (op o).width=17 := by cases o <;> rfl
  rw [w] at r
  change b+↑(26:Nat)≤c at t
  exact h _ (by omega) u

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape (f n) (build f (n+1) k)

def supply (f : Feed) (n : Nat) : Row := fun j =>
  if j<0 then build f n ((-j).toNat/69936+1) j else false

theorem stable (f : Feed) (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤69936*↑u) (b : -j≤69936*↑v) :
    build f n u j=build f n v j := by
  induction u generalizing n v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply tapeSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

theorem installed (f : Feed) (n : Nat) : LeftEq (supply f n) (tape (f n) (supply f (n+1))) := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply tapeSame _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

def board (f : Feed) (s : Phase) (east : Row) : Row := fun i =>
  if i< -9 then supply f 0 (i+9)
  else if i< -1 then (stored (stage s).data).testBit (i+9).toNat
  else if i= -1 then decide (s=.high) else east i

def state (f : Feed) (s : Phase) : Nat → Phase
  | 0 => s
  | n+1 => move (f n) (state f s n)

def Live (x : Row) (f : Feed) (n : Nat) (s : Phase) :=
  LeftEq (view x (-9)) (supply f n) ∧ Contact x s

theorem initial (f : Feed) (s : Phase) (east : Row) : Live (board f s east) f 0 s := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [view,board,if_pos (by omega),show (-9:Int)+i+9=i by omega]
  · intro i h
    rw [view,board,if_neg (by omega),if_pos (by omega)]
    rw [show ((-9:Int)+(0+↑i)+9).toNat=i by omega]
  cases s <;> simp [allowed,board]

variable {x : Row} {f : Feed} {s : Phase} {n : Nat}

theorem Live.round (h : Live x f n s) : Round x (f n) s (supply f (n+1)) :=
  ⟨h.1.trans (installed f n),h.2⟩

theorem Live.next (h : Live x f n s) : Live (run x period) f (n+1) (move (f n) s) :=
  h.round.next

theorem Live.after (h : Live x f 0 s) (k : Nat) :
    Live (run x (period*k)) f k (state f s k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,state]
    exact ih.next

theorem Live.read (h : Live x f 0 s) (k : Nat) :
    Has (run x (period*k+69919)) 0 8 (offer (f k) (state f s k)) := by
  rw [run_add]
  exact (h.after k).round.offer.2

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch

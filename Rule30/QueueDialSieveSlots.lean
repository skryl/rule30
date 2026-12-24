import Rule30.QueueDialSievePath

/-! Each station can discard all but twelve previous binary arrivals.
The finite history bound concerns one station. The number of
stations is unbounded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def agree (a b : Stream) (k : Nat) := ∀i,i≤k → a i=b i

theorem through (q : Nat) (a b : Stream) (h : agree a b 6) :
    gate q a=gate q b := by
  rw [gate,gate,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 4 (by decide),h 6 (by decide)]

theorem turns (q : Nat) (a b : Stream) (h : agree a b 12) :
    mark q a=mark q b := by
  rw [mark,mark,through q a b (fun i l => h i (by omega)),
    through (q+1) (fun i => a (2*i)) (fun i => b (2*i)) (fun i l => h _ (by omega))]

theorem shift (c : Light) (a b : Stream) (h : agree a b 11) :
    agree (nowSlot c a) (nowSlot c b) 12 := by
  intro i l
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem keeps (f g : Stream) (t : Nat) (h : agree (past f t) (past g t) 11)
    (e : f t=g t) : agree (past f (t+1)) (past g (t+1)) 11 := by
  rw [past,past,e]
  split
  · exact h
  exact fun i l => shift _ _ _ h i (by omega)

theorem extent (s q : Nat) (p : 0<s)
    (h : find feed s q ∨ virgin feed s q) : 2^q<2*s := by
  apply Ridge.reach _ _ p
  rcases h with h|h
  · exact .inr ((search ..).mp h)
  exact .inl ((reached _ _ p).mp h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve

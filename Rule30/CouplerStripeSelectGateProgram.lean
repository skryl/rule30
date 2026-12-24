import Rule30.CouplerStripeSelectGateMeet

/-! Ordinary writes, delayed returns and binary decisions can occur in any finite order. Addresses are absent from the passive layout. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

inductive Op where
  | put (n : Nat) (r : Record)
  | recall (n m : Nat) (p : Bool)
  | combine (n m : Nat) (r : Record) (f : Table)

def size : List Op → Int
  | [] => 1
  | .put n _::xs => port (size xs) n
  | .recall n m _::xs => Return.place (size xs) n m
  | .combine n m _ _::xs => port (port (size xs) m) n

def tape : List Op → Row
  | [] => blanks
  | .put n r::xs => Code.build (tape xs) (size xs) r n
  | .recall n m p::xs => Return.load (tape xs) (size xs) n m p
  | .combine n m r f::xs =>
    Code.build (build (tape xs) (size xs) f m) (port (size xs) m) r n

def seed (xs : List Op) (b : Bool) : Row := fun k =>
  if k<0 then false else
  if k<size xs then tape xs k else
  if k=size xs then b else decide (k=size xs+1)

def Has (x : Row) (xs : List Op) (b : Bool) := Dock x (tape xs) (size xs) b

def ticks : Op → Nat
  | .put n _ => delay n
  | .recall n m _ => Return.wait n m
  | .combine n m _ _ => delay n+(delay m+4)

def result : Op → Bool → Bool
  | .put _ r,b => emit r b
  | .recall _ _ p,b => Return.value p b
  | .combine _ _ r f,b => f (emit r b) (left r b)

theorem positive (xs : List Op) : 1≤size xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    cases a with
    | put n _ => rw [size,port];omega
    | recall n m _ =>
      have e := large n
      rw [size,Return.place,port,port]
      omega
    | combine n m _ _ => rw [size,port,port];omega

theorem space (xs : List Op) : tape xs (size xs-1)=false := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a with
    | put n r => exact Return.shielded (tape xs) (size xs) r n
    | recall n m p =>
      rw [size,tape,Return.load,Return.place,Return.shielded]
    | combine n m r f => rw [size,tape,Return.shielded]

theorem loaded (xs : List Op) (b : Bool) : Has (seed xs b) xs b := by
  have e := positive xs
  refine ⟨?_,?_,?_⟩
  · intro k l u
    rw [seed,if_neg (by omega),if_pos u]
  · rw [seed,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true rfl]

theorem finite (xs : List Op) (b : Bool) (k : Int)
    (h : k<0 ∨ size xs+1<k) : seed xs b k=false := by
  rw [seed]
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem step {x : Row} {xs : List Op} {a : Op} {b : Bool}
    (h : Has x (a::xs) b) : Has (right x (ticks a)) xs (result a b) := by
  have l := positive xs
  cases a with
  | put n r =>
    unfold Has at h
    rw [size,tape] at h
    exact h.next (by omega)
  | recall n m p => exact (Return.send _ _ _ n m p b l (space xs) h).2.2.2.2
  | combine n m r f =>
    unfold Has at h
    rw [size,tape] at h
    have g : 0≤port (size xs) m := by unfold port;omega
    have a := (h.ready g).contact.2
    rw [ticks,Switch.Register.add]
    exact operate (h.next g) (by omega) a.1 a.2.1 a.2.2.1

end Rule30.WriteChain.Select.Gate

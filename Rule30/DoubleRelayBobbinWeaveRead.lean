import Rule30.DoubleRelayBobbinWeaveWords

/-! The next n globally selected instructions distinguish every
pair of n-bit inputs. The operating tape at later rounds can be
exponentially larger than n. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def report (p : Bool) (u : Word) (k : Nat) : Word :=
  List.ofFn fun i : Fin k => control p u (i.val+1)

theorem tail (p : Bool) (u : Word) (k : Nat) :
    control p u (k+1)=control (p ^^ parity false u) (stretch p (prefixes false u)) k := by
  rw [control,states,Nat.add_comm,Machine.advance,Machine.state,Machine.state,action]
  rfl

theorem next_control (p : Bool) (u : Word) :
    control p u 1=(p ^^ parity false u) := by rw [control,states,Machine.state,Machine.state,action]

theorem order (p : Bool) (u v : Word) (l : u.length=v.length) (k : Nat)
    (h : ∀j,j<k → control p u (j+1)=control p v (j+1)) :
    Quiet k (add (bits u) (bits v)) := by
  induction k generalizing p u v with
  | zero =>
    refine ⟨u.length,fun i a => ?_⟩
    rw [add,outside u i a,outside v i (by omega)]
    rfl
  | succ k ih =>
    have q := h 0 (by omega)
    rw [next_control,next_control] at q
    have e : parity false u=parity false v :=
      (by decide : ∀a b c : Bool,(a ^^ b)=(a ^^ c) → b=c) _ _ _ q
    rw [Quiet,←(orders _ p _).1,←transduced p u v l e]
    apply ih (p ^^ parity false u)
    · rw [stretch_length,stretch_length,prefixes_length,prefixes_length,l]
    intro j a
    have z := h (j+1) (by omega)
    rw [tail p u,tail p v,←q] at z
    exact z

theorem injective (p : Bool) (u v : Word) (l : u.length=v.length)
    (h : ∀j,j<u.length → control p u (j+1)=control p v (j+1)) : u=v := by
  apply equal l
  apply determined (b:=order p u v l u.length h)
  intro j a
  rw [add,outside u j a,outside v j (by omega)]
  rfl

theorem distinguish (p : Bool) (u v : Word) (l : u.length=v.length)
    (h : report p u u.length=report p v u.length) : u=v := by
  apply injective p _ _ l
  intro j a
  have e := congrArg (fun w => w[j]?) h
  simpa [report,List.getElem?_ofFn,a] using e

end Rule30.DoubleRelay.Bobbin.Weave.Prefix

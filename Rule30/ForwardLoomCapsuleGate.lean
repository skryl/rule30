import Rule30.ForwardLoomCapsuleRaw

/-! Keep the whole history and every other site. Any of the
63 wrong assignments to the six sites blocks the alarm forever. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay)
open Beacon (Stable)

def inserted (v : Nat) := code ^^^ ((63-v) <<< 20)
def change (n v : Nat) := lay (pin n) 4 (inserted v)
def intact (n : Nat) (x : Row) :=
  ∀ j, (j<face n ∨ face n+5<j) → x j=run (board n true) 866 j

variable (n : Nat) {v : Nat}

theorem untouched : change n 63=run (board n true) 866 := by rw [landed];rfl

theorem value (h : v<64) (i : Fin 6) :
    change n v (face n+↑i.val)=v.testBit i.val := by
  rw [change,face,show pin n+21+↑i.val=pin n+1+↑(20+i.val:Nat) by omega,Canal.upper]
  exact (show ∀v : Fin 64,∀i : Fin 6,(inserted v.val).testBit (20+i.val)=
    v.val.testBit i.val by decide +kernel) ⟨v,h⟩ i

theorem same (h : v<64) : intact n (change n v) := by
  intro j l
  rw [landed,medium,change,lay,lay]
  split
  · rfl
  have s : 63-v<2^6 := by omega
  unfold face at l
  rw [inserted,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases u : (j-pin n-1).toNat ≥ 20
  · rw [decide_eq_true u,Bool.true_and,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.xor_false]
  rw [decide_eq_false u,Bool.false_and,Bool.xor_false]

theorem noPacket (h : v<63) : refused (change n v) := by
  have a : ∀v : Fin 63,Canal.inspect Canal.sleeps 35 4 (inserted v.val)=true := by
    decide +kernel
  have u := Canal.silent (a ⟨v,h⟩) (pin n)
  rintro ⟨i,q⟩
  have p := u (173+13*n) i
  rw [show pin n-41*↑(173+13*n:Nat)=0 by unfold pin origin;omega] at p
  exact p ((Canal.atZero _).mp q)

theorem reject (h : v<63) : Stable (trial n 866 (change n v)) :=
  continuation n (by decide) ⟨173+13*n,by unfold pin origin;omega,by omega⟩ (noPacket n h)

theorem gate (h : v<64) : Stable (trial n 866 (change n v)) ↔ v≠63 := by
  refine ⟨?_,fun _ => reject n (by omega)⟩
  rintro u rfl
  have p := u (date n)
  rw [trial,if_neg (by unfold date;omega),untouched,←run_add,show
    866+(date n-866)=date n by unfold date;omega,(report n).actual,(report n).expected] at p
  contradiction

theorem veto (i : Fin 6) :
    Stable (trial n 866 (flip (run (board n true) 866) (face n+↑i.val))) := by
  rw [landed,medium,face,show pin n+21+↑i.val=pin n+1+↑(20+i.val:Nat) by omega,Canal.complement]
  have v := reject n (v:=63-2^i.val)
    ((show ∀j : Fin 6,63-2^j.val<63 by decide) i)
  rw [change,show inserted (63-2^i.val)=code ^^^ 2^(20+i.val) from
    (show ∀j : Fin 6,inserted (63-2^j.val)=code ^^^ 2^(20+j.val) by decide +kernel) i] at v
  exact v

end Rule30.ForwardLoom.Capsule

import Rule30.QuickStopQueueSimulation

/-! A change between trial boundaries. The full western side
and the received alarm remain unchanged through the next boundary
by the light cone. Replay of the changed eastern data starts at
that boundary and can certify permanent silence. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Retry.Anchor.Duet (edit)

def driveFrom (z t : Nat) : Nat → Nat
  | 0 => z
  | j+1 => Watched.tick ((0x7c3:Nat).testBit ((t+j)%11)) (driveFrom z t j)

def revised (z i d t : Nat) := driveFrom (driveFrom z 0 d ^^^ 2^i) d (t-d)

def cut (x : Row) (d i : Nat) := Copy.flip (run x d) (1+↑i)

variable {x : Row} {n z d i k t : Nat}

private theorem roll (h : Upper x (n+k) z)
    (g : ∀ j<k,run x j 0=(0x7c3:Nat).testBit ((t+j)%11)) :
    Upper (run x k) n (driveFrom z t k) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1)=n+1+k by omega] at h
    have f := (ih h (fun j a => g _ (by omega))).step
    rw [g k (by omega)] at f
    exact f

private theorem switch (v : Upper (run x d) n z) :
    Upper (cut x d i) n (z ^^^ 2^i) := by
  intro j l
  rw [cut,Copy.flip,v _ l,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases b : i=j
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false b,Bool.xor_false]

theorem local_eq (x : Row) (m : d≤t) {s : Int} (l : s+↑t<1+↑i+↑d) :
    run (cut x d i) (t-d) s=run x t s := by
  have y : run (cut x d i) (t-d) s=run (run x d) (t-d) s := by
    apply light_cone
    intro j _ p
    rw [cut,Copy.flip,if_neg (by omega)]
  rw [y,←run_add,Nat.add_sub_of_le m]

theorem recovered (a : Primed (run x t)) (l : 20+t≤i+d) (m : d≤t) :
    Primed (run (cut x d i) (t-d)) := by
  constructor
  · intro r
    rw [local_eq _ m (by omega),a.1]
  rw [←a.2]
  apply Twenty.equal_mod
  intro j b
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,local_eq _ m (by omega)]

private theorem replay (h : Upper x (n+t) z) (m : d≤t) (l : 20+t≤i+d)
    (q : ∀ j<t,run x j 0=(0x7c3:Nat).testBit (j%11)) :
    Upper (run (cut x d i) (t-d)) n (revised z i d t) := by
  have y : Upper x (n+(t-d)+d) z := by rw [show n+(t-d)+d=n+t by omega];exact h
  have w := roll y (t:=0) (fun j p => by rw [Nat.zero_add];exact q j (by omega))
  apply roll (switch w)
  intro j b
  have g := local_eq (i:=i) x (d:=d) (t:=d+j) (s:=0) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at g
  rw [g,q _ (by omega)]

def Denied (x : Row) (d i : Nat) :=
  ∀ t,Retry.Anchor.Duet.edit x d (1+↑i) t 3=idle t ∧
    ¬alarm.fires (Retry.Anchor.Duet.edit x d (1+↑i) t)


theorem Stable.none (a : Primed x) (g : Stable x) (t : Nat) :
    ¬alarm.fires (run x t) := by
  intro h
  have v := (a.exact.2.2.1 .now).mp ⟨t,h⟩
  exact a.exact.1.mpr v ⟨0,fun j _ => by rw [g j,g (j+11),period]⟩

theorem protected_until (a : Primed x) (b : ∀ j<k,issued x j=false)
    (t : Nat) (l : t<11*k) :
    run x t 0=(0x7c3:Nat).testBit (t%11) ∧ run x t 3=idle t ∧
    ¬alarm.fires (run x t) := by
  have v := (a.visit (k:=t/11) (fun j e => b _ (by omega))).clock (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at v
  refine ⟨v,a.running b l,?_⟩
  intro h
  obtain ⟨j,p,q⟩ := (a.armed.spot .now t).mp h
  change t=11*j+10 at q
  have e := (a.visit (k:=j) (fun i u => b i (by omega))).wait
  exact Bool.false_ne_true (e.symm.trans p.1)

theorem denied {r : Nat} (a : Primed x)
    (u : Upper x (35+11*n+11*k) z) (p : ∀ j<k,issued x j=false)
    (l : 20+11*k≤i+d) (m : d≤11*k)
    (safe : Safe (revised z i d (11*k)) n r) : Denied x d i := by
  have y := protected_until a p
  have g := recovered (a.visit p) l m
  have f := quiet g (replay u m l (fun j e => (y j e).1)) safe
  intro t
  by_cases w : 11*k≤t
  · have h : Retry.Anchor.Duet.edit x d (1+↑i) t=run (run (cut x d i) (11*k-d)) (t-11*k) := by
      rw [Retry.Anchor.Duet.edit,if_neg (by omega),←run_add,
        show 11*k-d+(t-11*k)=t-d by omega];rfl
    rw [h]
    refine ⟨?_,f.none g _⟩
    rw [f _,idle,idle,show (t-11*k)%11=t%11 by omega]
  obtain ⟨_,v,j⟩ := y t (by omega)
  have same (s : Int) (h : s≤4) :
      Retry.Anchor.Duet.edit x d (1+↑i) t s=run x t s := by
    rw [Retry.Anchor.Duet.edit]
    split
    · rfl
    exact local_eq (i:=i) x (d:=d) (by omega) (by omega)
  rw [same _ (by decide)]
  refine ⟨v,?_⟩
  intro r
  apply j
  intro q
  have z : alarm.start+↑q.val≤4 := by
    have h := q.isLt
    change q.val<5 at h
    change (0:Int)+↑q.val≤4
    omega
  rw [←same _ z]
  exact r q

end Rule30.Quick.Stop.Free.Port.Queue

import Rule30.WatchHeadCanalLaneRecover

/-! The edited front does not need to reach the launch gate.
At tick 63810 it already lies behind a permanently silent station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
open Packet

variable (n : Nat)

private theorem stations (k : Nat) :
    Lower (run (board 0 n true) 63810) (station 0 n-41*↑k) k := by
  induction k with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    have h := active 0 n true
    rw [show T 0=63810 from rfl] at h
    exact h
  | succ k ih =>
    rw [show station 0 n-41*↑(k+1:Nat)=station 0 n-41*↑k-41 by omega]
    exact ih.west

private theorem shield {r t u : Nat} (p : t+u≤63810)
    (h : root 0 n≤(live 0 n).tap r) (i : Int) (l : i<topAt n) :
    run (edit 0 n r t) u i=run (board 0 n true) (t+u) i := by
  rw [run_add]
  apply light_cone
  intro j _ hi
  have c : topAt n+63810=root 0 n := by
    unfold topAt root
    rw [show T 0=63810 from rfl]
    omega
  rw [edit,flip,trial,if_neg (by omega)]

private theorem sealing {y : Row} {k l z : Nat}
    (b : topAt n+↑l=station 0 n-41*↑k+1) (w : l≤127620)
    (a : ∀ i<topAt n, y i=run (board 0 n true) 63810 i)
    (p : Has y (topAt n) (l+11) z) (e : z%2^l=target%2^l)
    (s : z >>> l∈safe (k%13)) :
    Locked y (station 0 n-41*↑k) k := by
  refine ⟨?_,z >>> l,s,?_⟩
  · intro i
    have o := stations n k i
    by_cases v : station 0 n-41*↑k-↑i<topAt n
    · exact (a _ v).trans o
    let j := (station 0 n-41*↑k-↑i-topAt n).toNat
    have small : j<l := by unfold j;omega
    have pos : topAt n+↑j=station 0 n-41*↑k-↑i := by unfold j;omega
    have c := congrArg (fun r => Nat.testBit r j) e
    dsimp only at c
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true small,Bool.true_and,Bool.true_and,p _ (by omega),aligns _ _ (by omega),pos] at c
    exact c.trans o
  intro i h
  rw [Nat.testBit_shiftRight,p _ (by omega),
    show topAt n+↑(l+i:Nat)=station 0 n-41*↑k+1+↑i by omega]

private theorem suppress {r t d k : Nat} (s : t+d=63810) (a : root 0 n≤(live 0 n).tap r)
    (w : k≤63823+n) (l : Locked (run (edit 0 n r t) d) (station 0 n-41*↑k) k) :
    ¬Watched.alarm.eventually (edit 0 n r t) := by
  rintro ⟨u,g⟩
  by_cases f : u<d
  · have far : 1<topAt n := by
      unfold topAt station site distance
      rw [show T 0=63810 from rfl]
      omega
    rw [Watched.alarm_iff,shield n (by omega) a _ (by omega),shield n (by omega) a _ far] at g
    exact noPrelude 0 n true (t+u) (by rw [show T 0=63810 from rfl];omega) ((Watched.alarm_iff _).mpr g)
  rw [show u=d+(u-d) by omega,run_add] at g
  rw [show station 0 n-41*↑k=site (63823+n-k) by
    unfold station site distance
    rw [show T 0=63810 from rfl]
    omega] at l
  exact absent l.forever ⟨_,g⟩

theorem parentLock :
    Locked (run (edit 0 n 7 7362) 56448) (station 0 n-41*↑(1661:Nat)) 1661 := by
  refine sealing n (l:=59507) (by unfold topAt;omega) (by decide) ?_ (parentCone n)
    heldParent.1 (by rw [heldParent.2];decide +kernel)
  exact shield n (t:=7362) (u:=56448) (by decide) (by rw [(pins 0 n).2.2.1];omega)

theorem birthLock :
    Locked (run (edit 0 n 7 6930) 56880) (station 0 n-41*↑(1672:Nat)) 1672 := by
  refine sealing n (l:=59056) (by unfold topAt;omega) (by decide) ?_ (birthCone n)
    heldBirth.1 (by rw [heldBirth.2];decide +kernel)
  exact shield n (t:=6930) (u:=56880) (by decide) (by rw [(pins 0 n).2.2.1];omega)

theorem headLock :
    Locked (run (edit 0 n 1 0) 63810) (station 0 n-41*↑(1879:Nat)) 1879 := by
  refine sealing n (l:=50569) (by unfold topAt;omega) (by decide) ?_ (headCone n)
    heldHead.1 (by rw [heldHead.2];decide +kernel)
  exact shield n (t:=0) (u:=63810) (by decide) (by rw [(pins 0 n).1];omega)

theorem parentSilence : ¬Watched.alarm.eventually (edit 0 n 7 7362) :=
  suppress n (by decide) (by rw [(pins 0 n).2.2.1];omega) (by omega) (parentLock n)

theorem birthSilence : ¬Watched.alarm.eventually (edit 0 n 7 6930) :=
  suppress n (by decide) (by rw [(pins 0 n).2.2.1];omega) (by omega) (birthLock n)

theorem headSilence : ¬Watched.alarm.eventually (edit 0 n 1 0) :=
  suppress n (by decide) (by rw [(pins 0 n).1];omega) (by omega) (headLock n)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice

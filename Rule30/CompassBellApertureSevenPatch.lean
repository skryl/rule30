import Rule30.CompassBellApertureSevenVeto
import Rule30.CompassBellApertureSevenStripeSource

/-!
A constant 67-site patch at offset 15n. Everything outside those
sites can stay equal to the untouched ether. The first report comes
after 10n requests with exactly the last one unvetoed.
-/
namespace Rule30.Watched.Control.Seven.Edge

def payload (n : Nat) := List.ofFn (fun i : Fin (reach n-1) =>
  (train n stone).testBit (i.val+1))

theorem fitsPatch {n : Nat} (h : 0<n) :
    ∀ j : Nat,j<reach n → seed (payload n) (1+↑j)=(train n stone).testBit j := by
  intro j l
  cases j with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [train,extend,Motion.bottom _ _ _ 0 (by decide)]
    rfl
  | succ j =>
    rw [show (1+↑(j+1:Nat):Int)=2+↑j by omega,literal _ _ (by
      rw [payload,List.length_ofFn];omega)]
    simp only [payload,List.getElem_ofFn]

theorem visible {n : Nat} (h : 0<n) (i : Int) (l : i≤reach n) :
    stripe.row (payload n) i=row (train n stone) i := by
  rw [encoded]
  by_cases e : i≤0
  · rw [(leading _).stable i e,row,left _ _ e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,fitsPatch h _ (by omega)]

theorem shifted (n : Nat) : row (train n stone)=FeedRail.shift (15*n) (row stone) := by
  induction n with
  | zero => exact (FeedRail.shift_zero _).symm
  | succ n ih =>
    rw [train,laid,ih,Nat.mul_succ,FeedRail.shifts]

theorem exterior {n : Nat} (h : 0<n) (i : Int) (l : i≤15*n ∨ 15*n+67<i) :
    stripe.row (payload n) i=wall 0 i := by
  rcases l with l|l
  · rw [visible h i (by unfold reach;omega),shifted,FeedRail.shift,row,left _ _ (by omega),
      wall,wall,show (i-↑(15*n:Nat))%15=i%15 by omega]
  rw [encoded]
  exact clear _ 0 _ (by rw [payload,List.length_ofFn];unfold reach;omega)

theorem interior {n : Nat} (h : 0<n) (j : Nat) (l : j<67) :
    stripe.row (payload n) (15*n+1+↑j)=stone.testBit j := by
  rw [visible h _ (by unfold reach;omega),shifted,FeedRail.shift,
    show (15*n+1+↑j:Int)-↑(15*n:Nat)=1+↑j by omega,row,right]

theorem arrives {n : Nat} (h : 0<n) :
    First (stripe.row (payload n)) (70*n) ∧
    Attempts (stripe.row (payload n)) (10*n) ∧
    Halts CTS.next target.marked (CTS.initial target.prog (tape (payload n))) := by
  have a : First (stripe.row (payload n)) (70*n) := by
    rw [encoded];exact persistent (leading _).stable (fitsPatch h)
  refine ⟨a,?_,(alarm_iff _).mp ⟨_,a.1⟩⟩
  rw [encoded]
  exact ongoing (leading _).stable (fitsPatch h)

theorem late (m : Nat) :
    ∃ w : List Bool, m<w.length ∧ alarm.eventually (stripe.row w) ∧
      ∀ t≤m, ¬alarm.fires (run (stripe.row w) t) := by
  have a := (arrives (Nat.succ_pos m)).1
  exact ⟨payload (m+1),by rw [payload,List.length_ofFn];unfold reach;omega,
    ⟨_,a.1⟩,fun t l => a.2 t (by omega)⟩

end Rule30.Watched.Control.Seven.Edge

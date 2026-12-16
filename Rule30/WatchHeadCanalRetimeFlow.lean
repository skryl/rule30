import Rule30.WatchHeadCanalRetimeReady

/-! A low contact is applied at the specified tick, just before
stepping. The incoming and outgoing station pairs remain untouched. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Packet

variable {y : Nat → Row} {b : Int} {t : Nat} {s : Stage} {ds : List Stage}
  {a : Bool} {g : Gate}

theorem verify (f : follows y b g) (h : Lower (y t) b (12+t)) (w : s.holds (y t) b)
    (c : valid g a t s ds=true) (limit : t+ds.length≤129) :
    (∀i,t≤i → i<t+ds.length → Lower (y i) b (12+i) ∧ ¬hit (y i) b ∧ sees (y i) b g a i) ∧
    Lower (y (t+ds.length)) b (12+(t+ds.length)) ∧
    Has (y (t+ds.length)) (b+1) 16 0xadb := by
  induction ds generalizing t s with
  | nil =>
    obtain ⟨v,hv,u⟩ := w
    rw [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at c
    have e : s.val v%2^16=0xadb := beq_iff_eq.mp (c.2 _ hv)
    refine ⟨fun i l r => by simp at r;omega,h,?_⟩
    intro i hi
    rw [←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at c
    rw [List.length_cons] at limit
    obtain ⟨p,q,r⟩ := touch h w c.1.1
    obtain ⟨dark,l,m⟩ := Stage.advance q r c.1.2
    rw [onPair] at dark
    rw [←f t (by omega),Nat.add_assoc] at l
    rw [←f t (by omega)] at m
    obtain ⟨u,v⟩ := ih l m c.2 (by omega)
    rw [List.length_cons,show t+(es.length+1)=t+1+es.length by omega]
    refine ⟨?_,v⟩
    intro i hi li
    by_cases k : i=t
    · subst i;exact ⟨h,dark,p⟩
    exact u _ (by omega) li

theorem finish (f : follows y b g) (i : Nat) (l : 27<i) (k : Nat) (e : i+k≤129) :
    y (i+k)=run (y i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,f _ (by omega),free _ (by omega),plain,ih (by omega)]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime

import Rule30.PentaTollSwiftWakeBellResult

/-!
A physical statement at the same four stationary sites for all
rounds. At every true doubling, arbitrarily late output bits on
the new ray force further reports by a distance deadline. Changing
only the indicated bit reverses exactly one of the two comparison
channels later. The OR can stay high if the other channel is high.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
set_option Elab.async false
set_option maxHeartbeats 2200000

def Witness (x : Nat → Row) (t : Nat) (q : Int) :=
  q≤ -9 ∧ mismatch (x t) q ∧
  (∃ u,t≤u ∧ u≤t+(-q).toNat ∧ alarm (x u) 0) ∧
  let d := (-9-q).toNat
  let z := channels (x (t+d)) 0
  channels (run (invert (x t) q) d) 0=(z.1,!z.2)

def Visible (n : Nat) (a b f : Bool) (c : ZeroReturn.State) :=
  ∀ bound,∃ k,bound≤k ∧
    let x := stage a b f
    let u := c.rounds x k
    let v := u.next x
    bound<u.width ∧ Exact x u ∧ Exact x v ∧ v.width=2*u.width ∧
    ∀ t,10+v.tick≤t → ↑(distance n)+v.site-↑t≤ -9 →
      ∃ r,(r=t ∨ r=t+u.width) ∧ Witness (shot n a b f) r (↑(distance n)+v.site-↑r)

theorem continueAt (n : Nat) (a b f : Bool) {t : Nat} (l : 10≤t) (d : Nat) :
    shot n a b f (t+d)=run (shot n a b f t) d := by
  rw [shot,if_neg (by omega),shot,if_neg (by omega),←run_add,
    show t+d-10=t-10+d by omega]

theorem witness (n : Nat) (a b f : Bool) (t : Nat) (q : Int)
    (l : 10≤t) (p : q≤ -9) (u : mismatch (shot n a b f t) q) :
    Witness (shot n a b f) t q := by
  obtain ⟨d,g,r⟩ := report (i:=0) u (by omega)
  refine ⟨p,u,⟨t+d,by omega,by omega,?_⟩,?_⟩
  · rw [continueAt _ _ _ _ l];exact r
  dsimp only
  rw [continueAt _ _ _ _ l]
  exact changes _ (i:=0) (j:=q) (by omega)

theorem visible (n : Nat) (a b f : Bool) {c : ZeroReturn.State}
    (g : Dynamic (stage a b f) c) : Visible n a b f c := by
  intro bound
  obtain ⟨k,l,d,_,v,r⟩ := g.2.2 bound bound
  let x := stage a b f
  let u := c.rounds x k
  let w := u.next x
  refine ⟨k,l,d,g.1 k,g.1 (k+1),v,?_⟩
  intro t h p
  change 10+w.tick≤t at h
  change ↑(distance n)+w.site-↑t≤ -9 at p
  have cap : Contact x (-↑(base n)) w.site w.tick u.width := r _
  have z := room n
  obtain ⟨s,q,m,_,_⟩ := cap (t-10) (by omega) (by omega)
  have e : 10+s=t ∨ 10+s=t+u.width := by omega
  refine ⟨10+s,e,witness n a b f _ _ (by omega) ?_ ?_⟩
  · change ↑(distance n)+w.site-↑(10+s:Nat)≤ -9
    omega
  have j := (mismatchAt x s w.site).mp m
  unfold x at j
  rw [physical n,physical n,
    show (↑(distance n):Int)+(w.site-8)-↑(10+s:Nat)=↑(distance n)+w.site-↑(10+s:Nat)-8
      by omega] at j
  exact j

theorem combined (n : Nat) (a b f : Bool) (p : route a b f≠0) :
    Reports (shot n a b f) (distance n+route a b f) ∧
    ∃ s,s≤10 ∧ Dynamic (stage a b f) (clock (route a b f) s) ∧
      Visible n a b f (clock (route a b f) s) := by
  obtain ⟨s,l,g⟩ := running a b f p
  have v := detected n a b f
  rw [Result,if_neg p] at v
  exact ⟨v,s,l,g,visible _ _ _ _ g⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell

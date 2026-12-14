import Rule30.PairStart

/-!
The complete physical layout. The sites 175 and 177 are independently
writable at time zero. The unmodified trajectory supplies both inputs
to each gate. An old result crosses the next operation twice, once
through each of the two distinguishable registers.
-/
namespace Rule30.Rotor.Front.Pair.Launch
open Ruler

private theorem translate (p : Program) (x y : Bool) (t : Nat) (j : Int) :
    run (frame (prepared p x y) 687) t j=
      run (computer p x y) (687+t) (j+2456) := by
  rw [computer,translated,show j+2456+ -1769=j+687 by omega]
  have h := congrFun (add (prepared p x y) 687 t) (j-t)
  rw [frame,frame,Int.sub_add_cancel,show j-↑t+↑(687+t:Nat)=j+687 by omega] at h
  exact h.symm

theorem orbit (p : Program) (x y : Bool) (n : Nat) :
    sample (computer p x y) (687+cost duration p n) (atSite p n)=state p (x,y) n ∧
    run (computer p x y) (687+cost duration p n) (atSite p n-29)=p n := by
  have h := read (activate p x y) n
  rw [sample,translate,translate,translate,
      show site p n+2456=atSite p n by rfl,
      show site p n+34+2456=atSite p n+34 by unfold atSite;omega,
      show site p n-29+2456=atSite p n-29 by unfold atSite;omega] at h
  exact h

theorem entered (p : Program) (x y : Bool) :
    sample (computer p x y) 687 0=(x,y) :=
  (orbit p x y 0).1

theorem sample_loop (x y : Bool) (n : Nat) :
    sample (computer loop x y) (687+1560*n) (-403*n)=state loop (x,y) n := by
  have h := (orbit loop x y n).1
  rw [(normal n).1,atSite,(normal n).2.2,
      show (-2456:Int)-403*n+2456= -403*n by omega] at h
  exact h

theorem feedback (x y : Bool) (n : Nat) :
    let w := computer loop x y
    let t := 687+1560*n
    let j : Int := -403*n
    run w (t+1560) (j-403)=!(run w t j && run w t (j+34)) ∧
    run w (t+1560) (j-403+34)=run w t j := by
  dsimp only
  have q := sample_loop x y (n+1)
  rw [state,← sample_loop x y n,show 687+1560*(n+1)=687+1560*n+1560 by omega,
      show (-403:Int)*↑(n+1:Nat)= -403*n-403 by omega,sample,sample,act] at q
  dsimp only [loop,Bool.false_eq_true,if_false] at q
  exact Prod.mk.inj q

theorem controlled (b : Program) (x y : Bool) (n : Nat) :
    let w := computer (order b) x y
    let t := 687+1755*n
    let j : Int := -451*n
    let c := run w t (j-29)
    let u := run w t j
    let v := run w t (j+34)
    c=b n ∧ sample w (t+1755) (j-451)=(!(u && (v ^^ c)),!(u ^^ c)) := by
  dsimp only
  have a := orbit (order b) x y (2*n)
  have d := (orbit (order b) x y (2*(n+1))).1
  rw [(clock b n).1,(clock b n).2.2,even] at a
  rw [(clock b (n+1)).1,(clock b (n+1)).2.2,
      show 687+1755*(n+1)=687+1755*n+1755 by omega,
      show (-451:Int)*↑(n+1:Nat)= -451*n-451 by omega,
      show 2*(n+1)=2*n+1+1 by omega,state,state,even,odd,← a.1] at d
  refine ⟨a.2,?_⟩
  rw [d,a.2]
  exact (show ∀ (c x y : Bool), act (!c) (act c (x,y))=
    (!(x && (y ^^ c)),!(x ^^ c)) by decide) _ _ _

set_option exponentiation.threshold 2000 in
theorem blank (p : Program) (x y : Bool) (j : Int) (hi : 763≤j) : computer p x y j=false := by
  rw [computer,shift,prepared,if_neg (by omega)]
  have e : wire x y<2^1451 := by cases x <;> cases y <;> decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega)))

theorem common (p : Program) (m l : Nat) (pos : 0<l) (rep : ∀ n, m≤n → p (n+l)=p n) :
    ∃ (cut : Int) (d : Nat), 0<d ∧ ∀ x y,
      (∀ j<cut, computer p x y (j-d)=computer p false false j) ∧
      (∀ j, 763≤j → computer p x y j=false) := by
  obtain ⟨a,d,h,e⟩ := (activate p false false).periodic m l pos rep
  have v : Pulse.eventuallyRepeats (prepared p false false) := by
    apply Pulse.half_period 687 687 d (a-d) h
    intro j lo
    have f := e (j+d) (by omega)
    rw [Int.add_sub_cancel] at f
    exact f
  obtain ⟨k,r,hr,g⟩ := v
  refine ⟨min 0 (k+1769),r,hr,fun x y => ⟨fun j lo => ?_,blank p x y⟩⟩
  rw [independent _ _ _ false false _ (by omega) (by omega),computer,shift,shift,
      show j-↑r+ -1769=j+ -1769-r by omega,g _ (by omega)]

def finite (p : Program) (x y : Bool) (n : Nat) : Row := fun j =>
  if j< -688-↑(cost width p n) then false else computer p x y j

theorem patch (x y : Bool) (n : Nat) (j : Int)
    (outside : j< -688-1963*n ∨ 763≤j) : finite loop x y n j=false := by
  rw [finite,(normal n).2.1]
  split
  · rfl
  exact blank _ _ _ _ (by omega)

theorem replay (x y : Bool) {k n : Nat} (le : k≤n) :
    sample (finite loop x y n) (687+1560*k) (-403*k)=state loop (x,y) k := by
  rw [← sample_loop,sample,sample]
  congr 1 <;> apply light_cone <;> intro j lo hi <;>
    exact if_neg (by rw [(normal n).2.1];omega)

end Rule30.Rotor.Front.Pair.Launch

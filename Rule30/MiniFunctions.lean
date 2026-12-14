import Rule30.MiniContact

/-!
One actual first write, one intervention, two subsequent targets.
With h recording whether the first departure is kept and u the
independent later operand, the first target is u XOR h, the next
operand is NAND(u,h), and the second written target is u AND h.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)

def tick (a : Nat) := 28*a+9
def site (a : Nat) : Int := -25687-12*a

/-- Keep the fresh departure (h=true), or restore only that cell to
its stock value (h=false). -/
def trial (r : Row) (a : Nat) (h : Bool) :=
  Forward.put (run r (tick a)) (site a) (!h)

structure Uses (v : Row) (j : Int) (u h : Bool) : Prop where
  incoming : right v 17967 (j+14) = u
  old : right v 17976 j = h
  first_write : right v 17977 j = (u ^^ h)
  linked : right v 17995 (j-26) = !(u && h)
  second_old : right v 18004 (j-40) = true
  second_write : right v 18005 (j-40) = (u && h)

variable {r : Row} {a : Nat}

theorem First.ordinary (e : First r a) : trial r a true = run r (tick a) := by
  have z : run r (tick a) (site a) = false := by
    rw [show site a=ray a+↑(28*a+9:Nat) by unfold site ray;omega]
    exact e.value
  funext i
  rw [trial,Forward.put]
  split
  · rename_i h
    rw [h,z];rfl
  rfl

theorem resumed (r : Row) (a t : Nat) (d : Int) :
    right (trial r a false) t (site a+d) =
      right (restore (front r a)) t (-25696+d) := by
  apply Spatial.cone
  intro l _
  rw [trial,restore,Forward.put,Forward.put]
  by_cases e : d+l=0
  · rw [if_pos (by omega),if_pos (by omega)];rfl
  rw [if_neg (by omega),if_neg (by omega),forward,Ground.right,
    show -25696+d+l-40*a+↑(28*a+9:Nat) = site a+d+l by unfold site;omega]
  rfl

private theorem relabel {s t : Nat} {i j : Int} {x : Bool} (e : run r s i=x)
    (a : Nat) (time : s=tick a+t) (pos : i=j+t) :
    right (run r (tick a)) t j=x := by
  rw [Ground.right,← run_add,← time,← pos,e]

theorem normal (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a+642) :
    Uses (run (row xs x) (tick a)) (site a) (eval xs x (a+642)) true := by
  let k := a+642
  have hk : xs.length≤k := by unfold k;omega
  have v : eval xs x (k+1)= !eval xs x k := by rw [flips _ _ k hk]
  have w : eval xs x (k+1+1)=eval xs x k := by rw [flips _ _ _ (by omega),v,Bool.not_not]
  have first := events xs x k
  have second := events xs x (k+1)
  rw [List.drop_eq_nil_of_le hk,v] at first
  rw [List.drop_eq_nil_of_le (by omega),v,w] at second
  have old : (current []).2=true := rfl
  have l := first.old
  have s := second.old
  rw [old] at l s
  have t : (eval xs x k ^^ true) = !eval xs x k := by cases eval xs x k <;> rfl
  constructor
  · exact relabel first.input a (by unfold k tick;omega) (by unfold k site;omega)
  · exact relabel l a (by unfold k tick;omega) (by unfold k site;omega)
  · rw [t];exact relabel first.written a (by unfold k tick;omega) (by unfold k site;omega)
  · rw [Bool.and_true]
    exact relabel first.linked a (by unfold k tick;omega) (by unfold k site;omega)
  · exact relabel s a (by unfold k tick;omega) (by unfold k site;omega)
  · rw [Bool.and_true]
    exact relabel second.written a (by unfold k tick;omega) (by unfold k site;omega)

theorem ordinary (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) :
    Uses (run (row xs x) (tick a)) (site a) (eval xs x a) true := by
  have g := normal xs x a (by omega)
  rw [twice xs x a le 321] at g
  exact g

theorem restored (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) :
    Uses (trial (row xs x) a false) (site a) (eval xs x a) false := by
  have g := sites xs x a le
  dsimp only at g
  have s (t : Nat) : right (trial (row xs x) a false) t (site a) =
      right (restore (front (row xs x) a)) t (-25696) := by
    simpa only [Int.add_zero] using resumed (row xs x) a t 0
  constructor
  · refine Eq.trans (Spatial.cone ?_) (ordinary xs x a le).incoming
    intro j _
    rw [trial,Forward.put,if_neg (by omega)]
  · rw [s];exact g.1
  · rw [s,Bool.xor_false];exact g.2.1
  · rw [show site a-26=site a+(-26) by omega,resumed,Bool.and_false]
    exact g.2.2.1
  · rw [show site a-40=site a+(-40) by omega,resumed]
    exact g.2.2.2.1
  · rw [show site a-40=site a+(-40) by omega,resumed,Bool.and_false]
    exact g.2.2.2.2

theorem functions (xs : Records) (x : Bool) (a : Nat) (far : 94*xs.length≤a) (h : Bool) :
    Uses (trial (row xs x) a h) (site a) (eval xs x a) h := by
  cases h with
  | true => rw [(activation xs x a far).ordinary];exact ordinary _ _ _ (by omega)
  | false => exact restored _ _ _ (by omega)

theorem unbounded (xs : Records) (x u : Bool) (n : Nat) :
    ∃ a, n<a ∧ First (row xs x) a ∧ eval xs x a=u ∧
      ∀ h, Uses (trial (row xs x) a h) (site a) u h := by
  let b := n+1+94*xs.length
  have e : ∃ a, b≤a ∧ eval xs x a=u := by
    by_cases h : eval xs x b=u
    · exact ⟨b,by omega,h⟩
    refine ⟨b+1,by omega,?_⟩
    rw [flips xs x b (by unfold b;omega)]
    cases f : eval xs x b <;> cases u <;> simp_all
  obtain ⟨a,ge,f⟩ := e
  have far : 94*xs.length≤a := by unfold b at ge;omega
  exact ⟨a,by unfold b at ge;omega,activation xs x a far,f,fun h => by
    rw [← f];exact functions xs x a far h⟩

end Rule30.Diagonal.Packets.Mini.Contact

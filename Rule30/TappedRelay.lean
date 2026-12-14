import Rule30.TappedContacts
import Rule30.TappedRoute

/-!
A freshly read destination writes tap 10. At its next return the
complement of tap 10 is the enable bit for a write to tap 11. Undoing
tap 10 alone reverses that update, repeatedly.
-/
namespace Rule30.Ruler.Tapped.Six.Route

def receive (k : Nat) (b : Bool) := frame (reader k b) 2
def offset (b : Bool) := time 0 b+2

theorem arrive (k : Nat) (b : Bool) :
    receive k b = frame seed (393216*k+offset b) := by
  rw [receive,stamp,← add,
    show time k b+2=393216*k+offset b by unfold offset time writeTime before first;omega]

theorem later (k : Nat) (b : Bool) :
    frame (receive k b) 393216 = receive (k+1) b := by
  rw [arrive,arrive,← add,Nat.mul_succ]
  rw [show 393216*k+offset b+393216=393216*k+393216+offset b by omega]

theorem levels (k : Nat) (b : Bool) :
    receive k b (-22)=(decide (k%2=1) ^^ b) ∧
    receive (k+1) b (-23)=(receive k b (-23) ^^ !receive k b (-22)) := by
  refine ⟨(advance k b).2.2.2.2.1,?_⟩
  have a : receive 0 b (-22)=b := by
    rw [receive,(advance 0 b).2.2.2.2.1];simp
  have lo : frame seed (offset b) (-22)=b := by
    rw [arrive,Nat.mul_zero,Nat.zero_add] at a;exact a
  have z : ruler.bias 10 (offset b)=(b ^^ true) := by
    obtain ⟨p,q⟩ := next_tap b
    change receive 0 b (-23)=b at p
    change receive 1 b (-23)=true at q
    rw [arrive,Nat.mul_zero,Nat.zero_add] at p
    rw [arrive,Nat.mul_one] at q
    rw [Engine.bias,tap11]
    change (frame seed (offset b) (-23) ^^ frame seed (393216+offset b) (-23))=(b ^^ true)
    rw [p,q]
  have c := (ruler.carry 10 (offset b) k).2
  rw [tap10,tap11,z,spacing] at c
  change frame seed (393216*(k+1)+offset b) (-23) =
    (frame seed (393216*k+offset b) (-23) ^^
      ((b ^^ true) ^^ (frame seed (393216*k+offset b) (-22) ^^ frame seed (offset b) (-22)))) at c
  rw [lo] at c
  rw [arrive,arrive,c]
  exact (show ∀ x y b : Bool, (x ^^ ((b ^^ true) ^^ (y ^^ b)))=(x ^^ !y)
    by decide) _ _ _

private theorem single (t : Nat) :
    ruler.swapBlock 10 t = Channel.flipAt (frame seed t) (-22) := by
  funext i
  by_cases eq : i= -22
  · subst i
    have a := ruler.source_changed 10 t
    rw [tap10] at a
    rw [Channel.flipAt,if_pos rfl]
    exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ a
  rw [ruler.untouched 10 t i (by rw [tap10,tap11];omega),Channel.flipAt,if_neg eq]
  rfl

theorem response (k : Nat) (b : Bool) (m : Nat) :
    let s := receive k b
    let e := Channel.flipAt s (-22)
    let d := 393216*m
    frame e d (-23)=(frame s d (-23) ^^ decide (m%2=1)) := by
  let t := 393216*k+offset b
  have h := ruler.transmits 10 t m
  rw [single,tap11,spacing,Nat.add_comm _ t,add ruler.x t] at h
  dsimp only
  rw [arrive]
  exact h

/-- Compare a fresh tap written by the preceding read and a single
raw change. At the following step the new tap controls exactly whether
the next address is updated. -/
theorem enable (k : Nat) (b : Bool) :
    let s := receive k b
    let e := Channel.flipAt s (-22)
    s (-22)=(decide (k%2=1) ^^ b) ∧
    frame s 393216 (-23)=(s (-23) ^^ !s (-22)) ∧
    frame e 393216 (-23)=(s (-23) ^^ s (-22)) := by
  obtain ⟨a,c⟩ := levels k b
  rw [← later] at c
  have q := response k b 1
  dsimp only at q ⊢
  refine ⟨a,c,?_⟩
  rw [Nat.mul_one,c] at q
  rw [q]
  exact (show ∀ a b : Bool, ((a ^^ !b) ^^ decide (1%2=1))=(a ^^ b) by decide) _ _

/-- Having reached tap 11, an edit to its phase code reaches any
specified finite list of higher taps. The intervening non-tap cells
of the code can now be part of the comparison. -/
theorem farther (k : Nat) (b : Bool) (d : Nat) :
    let x := frame (receive k b) 393216
    let t := 393216*(k+1)+offset b
    ∃ y, OneTap ruler 11 x y ∧
      (∀ j, j<ruler.fromSite (11+d) ∨ -23<j → y j=x j) ∧
      Reaches ruler 11 t y d := by
  dsimp only
  rw [later,arrive,← tap11]
  exact propagates ruler 11 _ d


private theorem preserve11 {x : Row} (q : x (-21)=true) (s : x (-22)=false) :
    frame x 2 (-23)=x (-23) := by
  change ((x (-23) ^^ (x (-22) || x (-21))) ^^
    ((x (-22) ^^ (x (-21) || x (-20))) || (x (-21) ^^ (x (-20) || x (-19)))))=x (-23)
  simp [q,s]

/-- At even occurrences the read chooses exactly one further write.
Both addresses have their old values at the read. They are written
at different times. Tap 10 changes two ticks later for a true bit.
Tap 11 changes one source period afterward for a false bit. -/
theorem cascade (n : Nat) (b : Bool) :
    let w := reader (2*n) b
    let s := frame w 2
    w (-20)=b ∧ w (-22)=false ∧
    s (-22) = (w (-22) ^^ w (-20)) ∧ s (-23)=w (-23) ∧
    frame s 393216 (-23)=(w (-23) ^^ !w (-20)) ∧
    frame (Channel.flipAt s (-22)) 393216 (-23)=(w (-23) ^^ w (-20)) := by
  let w := reader (2*n) b
  obtain ⟨r,q,t,_⟩ := advance (2*n) b
  have z : w (-22)=false := t.trans (by simp)
  obtain ⟨s,a,c⟩ := enable (2*n) b
  have p : receive (2*n) b (-22)=b := s.trans (by simp)
  have l : receive (2*n) b (-23)=w (-23) := preserve11 q z
  rw [p,l] at a c
  refine ⟨r,z,?_,l,?_,?_⟩
  · unfold w at z;rw [r,z,Bool.false_xor];exact p
  · rw [r];exact a
  rw [r];exact c

end Rule30.Ruler.Tapped.Six.Route

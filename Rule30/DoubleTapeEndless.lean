import Rule30.DoubleTapeParity
import Rule30.TransitFrontRegister

/-!
A full lower half-row matches one fixed infinite run until the incoming
marker reaches the detector. Its expanding left boundary forces distinct
carry rays at all dyadic delays. Any finite number of these taps recovers
the current transfer index modulo the corresponding power of two.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

variable {x z : Row} {o : Int} {a b : Nat}

theorem phase (s t : Nat) : frame (stock s) t=stock (s+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero]
  | succ t ih =>
    rw [add,ih,←Nat.add_assoc]
    funext j
    rw [tick,stock.next]

/-- Unlimited supply of stock above the command, omitting the arriving
marker. There is no dependence on a desired observation time. -/
def unlimited (x : Row) (o : Int) : Row :=
  fun j => if j<o then x j else stock 0 j

theorem Incoming.command (h : Incoming x o b) : x (o-1)=true := by
  have v := (h.driver 0 (by omega)).1
  rw [Ruler.origin,shift,show (-1:Int)+o=o-1 by omega] at v
  exact v.trans (by decide)

theorem upper (h : x (o-1)=true) (align : o%101=31) :
    Rightmost (shift (unlimited x o) o) (stock 820) (-1) := by
  constructor
  · rw [shift,show (-1:Int)+o=o-1 by omega,unlimited,if_pos (by omega),h]
    decide
  intro j hj
  rw [shift,unlimited,if_neg (by omega),stock,stock]
  exact bit.same (by omega)

private theorem driving (h : Incoming x o b) (t : Nat) (ht : t<2020*b+1870) :
    frame (shift x o) t (-1)=(!stock (820+t) (-1)) ∧
    frame (shift x o) t 0=stock (820+t) 0 := by
  let i := t/2020
  let k := t%2020
  have lt : i≤b := by unfold i;omega
  have d := (h.step i lt).driver k (by unfold i k;omega)
  have eq : frame (shift (run x (2020*i)) (o+2020*i)) k = frame (shift x o) t := by
    funext j
    rw [move,move,shift,shift,frame,frame,←run_add,
      show 2020*i+k=t by unfold i k;omega]
    congr 1
    unfold i k
    omega
  have e (j : Int) : stock (820+k) j=stock (820+t) j := by
    unfold stock
    apply bit.same
    unfold k
    omega
  rw [eq,e,e] at d
  exact d

/-- An arbitrary arriving counter and the infinite run agree on
every lower ray, including all intervening ticks before the gate. -/
theorem Incoming.sameLower (h : Incoming x o b)
    (q : Rightmost (shift z o) (stock 820) (-1)) (e : ∀ j<o, x j=z j)
    (t : Nat) (ht : t<2020*b+1870) (j : Int) (hj : j<o) :
    frame x t j=frame z t j := by
  have wall (u : Nat) (hu : u<2020*b+1870) :
      frame (shift x o) u (-1)=frame (shift z o) u (-1) ∧
      frame (shift x o) u 0=frame (shift z o) u 0 := by
    obtain ⟨p,r⟩ := driving h u hu
    have v := Ruler.front q u
    rw [phase] at v
    have a := (show ∀ p r : Bool, p≠r → p=(!r) by decide) _ _ v.1
    exact ⟨p.trans a.symm,r.trans (v.2 _ (by decide)).symm⟩
  have low (n : Int) (hn : n≤0) :
      frame (shift x o) t n=frame (shift z o) t n := by
    induction t generalizing n with
    | zero =>
      by_cases z : n=0
      · subst n
        exact (wall _ ht).2
      rw [Ruler.origin,Ruler.origin,shift,shift]
      exact e _ (by omega)
    | succ t ih =>
      by_cases a : n=0
      · subst n
        exact (wall _ ht).2
      by_cases d : n= -1
      · subst n
        exact (wall _ ht).1
      rw [add,add,tick,tick,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
        ih (by omega) _ (by omega)]
  have v := low (j-o) (by omega)
  rwa [move,move,shift,shift,Int.sub_add_cancel] at v

theorem Bank.unlimited (h : Bank x a) (le : leftCell a+1<o) :
    Bank (DoubleTape.unlimited x o) a := by
  apply h.copy
  intro j hj
  exact if_pos (by omega)

theorem unlimited.right (x : Row) (o : Int) (i : Nat) (j : Int) (hi : o≤j) :
    frame (unlimited x o) (2020*i) j=unlimited x o j := by
  have h (r : Int) (hr : o≤r) : unlimited x o r=stock 0 r := if_neg (by omega)
  rw [Ruler.same h _ _ hi,h _ hi,phase,stock,stock]
  exact bit.same (by omega)

private theorem mismatch (h : Bank z a) (m : Nat) (pos : 0<m) :
    frame z (2020*m) (leftCell a-1818*m) ≠ z (leftCell a-1818*m) := by
  rw [frame,show leftCell a-1818*m+↑(2020*m:Nat)=leftCell (a+m) by unfold leftCell;omega,
    (h.grow m).gap.2,h.gap.1 _ (by omega),stock,bit.same (j:=93) (by unfold leftCell;omega)]
  decide

/-- A finite search interval for each raw carry ray. The construction
uses the whole infinite orbit only as a proof of its availability. -/
theorem rays (h : Bank x a) (le : leftCell a+1<o) :
    ∃ r, Transit.Front.Rays (unlimited x o) 2020 r ∧
      ∀ i : Nat, leftCell a-1818*↑(2^i:Nat)≤r i ∧ r i<o := by
  let z := unlimited x o
  have tap (i : Nat) : ∃ j,
      Rightmost (frame z (2020*2^i)) z j ∧ leftCell a-1818*↑(2^i:Nat)≤j ∧ j<o := by
    have d := mismatch (h.unlimited le) (2^i) (Nat.two_pow_pos i)
    have hi (j : Int) (hj : o-1<j) : frame z (2020*2^i) j=z j :=
      unlimited.right x o _ j (by omega)
    obtain ⟨j,v⟩ := exists_rightmost (fun eq => d (congrFun eq _)) hi
    exact ⟨j,v,Int.le_of_not_gt (fun lt => d (v.2 _ lt)),
      Int.lt_of_not_ge (fun ge => v.1 (hi _ (by omega)))⟩
  exact ⟨fun i => Classical.choose (tap i),fun i => (Classical.choose_spec (tap i)).1,
    fun i => (Classical.choose_spec (tap i)).2⟩


def digits (x : Row) (r : Nat → Int) (i : Nat) : Arithmetic.Tape :=
  fun k => frame x (2020*i) (r k)

/-- The top n taps of one fixed infinite run form a full 2^n-cycle.
The same n sampled cells on an arbitrary finite countdown recover the
checkpoint number modulo 2^n, including at the first zero. -/
theorem Incoming.decode (h : Incoming x o b)
    (q : Rightmost (shift z o) (stock 820) (-1)) (e : ∀ j<o, x j=z j)
    {r : Nat → Int} (v : Transit.Front.Rays z 2020 r) (lo : ∀ k, r k<o)
    (i : Nat) (hi : i≤b) (n : Nat) :
    Transit.Front.find z 2020 r 0 0 (digits x r i) n = i%2^n := by
  have pos := Nat.two_pow_pos n
  have lt := Nat.mod_lt i pos
  apply v.unique lt
  intro k hk
  have p := v.periodic 0 0 (i%2^n) n (i/2^n) k hk
  rw [Nat.mod_add_div] at p
  have w := h.sameLower q e (2020*i) (by omega) (r k) (lo k)
  apply p.symm.trans
  simpa [Transit.Front.sample,digits] using w.symm

/-- Successive 2^k transfers complement the kth tap, even when
the later observation is at the live zero. -/
theorem Incoming.toggle (h : Incoming x o b)
    (q : Rightmost (shift z o) (stock 820) (-1)) (e : ∀ j<o, x j=z j)
    {r : Nat → Int} (v : Transit.Front.Rays z 2020 r) (lo : ∀ k, r k<o)
    (i k : Nat) (hi : i+2^k≤b) :
    digits x r (i+2^k) k=(!digits x r i k) := by
  have l : i≤b := Nat.le_trans (Nat.le_add_right _ _) hi
  rw [digits,digits,h.sameLower q e _ (by omega) _ (lo k),
    h.sameLower q e _ (by omega) _ (lo k),Nat.mul_add]
  exact v.flip _ _


end Rule30.Rotor.Front.Pair.Compass.DoubleTape

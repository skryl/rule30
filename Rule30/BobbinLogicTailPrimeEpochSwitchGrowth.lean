import Rule30.BobbinLogicTailPrimeEpochSwitchRun
import Rule30.BobbinLogicTailPrimeEpochCycleWords

/-!
At any fixed phase of either counter program the live payload has
unboundedly many dyadic digits. These are raw bits of the operand
tape on the same orbit. A digit's position can depend on that tape.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open EpochCycle (Anti Digits)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {back : Bool} {s u : Tape} {n d m k : Nat}

/-- Every new command really starts from the preceding evolving payload. -/
theorem restart (back : Bool) (s : Tape) (j : Nat) :
    load back (visit back s j)=age (512*j) (load back s) := by
  rw [launched]
  funext i
  by_cases e : i<23
  · exact (leading _ _ _ e).trans (restored _ _ _ _ e).symm
  rw [load,Rec.concat,if_neg e,drop,Nat.add_sub_of_le (by omega : 23≤i)]

theorem iterate (back : Bool) (s : Tape) (i j : Nat) :
    visit back s (i+j)=visit back (visit back s j) i := by
  rw [launched,launched back (visit _ _ _),restart,Nat.mul_add,compose]

theorem growing (h : Edge s d) (back : Bool) (j : Nat) :
    Edge (visit back s j) (d+24576*j) := by
  have e : Edge (load back s) (23+d) := by
    have a (i : Nat) : load back s (23+i)=s i := congrFun (extract _ _) _
    refine ⟨(a d).trans h.1,?_⟩
    intro i l
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 23≤i)
    exact (a k).trans (h.2 _ (by omega))
  have q := e.walk (Twin.train clock.reverse [] (512*j))
  rw [Twin.train_len,List.length_nil,List.length_reverse,Nat.add_zero,
    show clock.length=24 by rfl,
    show 23+d+2*(24*(512*j))=23+(d+24576*j) by omega] at q
  rw [launched]
  exact ⟨q.1,fun i l => q.2 (23+i) (by omega)⟩

private theorem first (e : s d≠u d) : ∃n≤d,Same n s u ∧ s n≠u n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases f : Same d s u
    · exact ⟨d,by omega,f,e⟩
    have g : ∃j<d,s j≠u j := by
      apply Classical.byContradiction
      intro l
      exact f fun j a => Classical.byContradiction fun q => l ⟨j,a,q⟩
    obtain ⟨j,l,q⟩ := g
    obtain ⟨n,b,r⟩ := ih j l q
    exact ⟨n,by omega,r⟩

def Digit (back : Bool) (s : Tape) (k m : Nat) :=
  Same m (visit back s (2^k)) s ∧ visit back s (2^k) m≠s m

theorem exists_digit (h : Edge s d) (back : Bool) (k : Nat) :
    ∃m≤d+24576*2^k,Digit back s k m := by
  have e := (growing h back (2^k)).1
  have f := h.2 (d+24576*2^k) (by have := Nat.two_pow_pos k;omega)
  exact first (s:=visit back s (2^k)) (u:=s) (d:=d+24576*2^k) (by rw [e,f];decide)

theorem Digit.during (h : Digit back s k m) (i : Nat) :
    Same m (visit back s (i+2^k)) (visit back s i) ∧
      visit back s (i+2^k) m≠visit back s i m := by
  rw [iterate]
  have f := (retained back _ s (time i) m).mpr h.1
  refine ⟨f,fun q => h.2 ((retained back _ s (time i) (m+1)).mp ?_ m (by omega))⟩
  intro a l
  by_cases e : a=m
  · subst a;exact q
  exact f _ (by omega)

theorem Digit.doubled (h : Digit back s k m) :
    Same (m+1) (visit back s (2^(k+1))) s := by
  obtain ⟨u,v⟩ := h.during (2^k)
  rw [Nat.pow_succ,Nat.mul_two]
  intro i l
  by_cases p : i=m
  · subst i
    exact (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ v h.2
  exact u.trans h.1 i (by omega)

theorem Digit.lt (h : Digit back s k m) (q : Digit back s (k+1) n) : m<n :=
  Nat.lt_of_not_ge fun e => q.2 (h.doubled n (by omega))

theorem hierarchy (h : Edge s d) (back : Bool) :
    ∃R : Nat → Nat,(∀k,R k≤d+24576*2^k) ∧ (∀k,R k<R (k+1)) ∧
      (∀k,Digit back s k (R k)) := by
  let R := fun k => Classical.choose (exists_digit h back k)
  have e (k : Nat) : R k≤d+24576*2^k ∧ Digit back s k (R k) :=
    Classical.choose_spec (exists_digit h back k)
  exact ⟨R,fun k => (e k).1,fun k => (e k).2.lt (e (k+1)).2,fun k => (e k).2⟩

theorem digits {R : Nat → Nat} (h : ∀k,Digit back s k (R k)) (a b : Nat) :
    Digits (fun i j => visit back s (a+2^b*j) (R (b+i))) := by
  intro i j
  dsimp only
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.pow_add]
  exact ((h _).during _).2

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

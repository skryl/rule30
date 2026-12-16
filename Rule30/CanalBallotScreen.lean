import Rule30.WatchHeadCanalPollClock

/-!
Finite apertures with arbitrary fresh input at their eastern edge.
Recompute a sequence of projections, then validate every transition
against both possible next eastern bits. No table of stages is required.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
open Packet

def project (t : Nat) (d : Stage) : Stage :=
  let words := d.free.flatMap (fun v => [d.output t v false,d.output t v true])
  let low := words.headD 0%2^d.fixed
  let cut := if words.all (fun v => v%2^d.fixed == low) then d.fixed else d.fixed-1
  ⟨cut,words.headD 0%2^cut,(words.map (fun v => (v>>>cut) % 64)).eraseDups⟩

def check (k : Nat) (ok : Nat → Bool) : Nat → Nat → Stage → Bool
  | 0,_,d => decide (k≤d.width) && d.free.all (fun v => ok (d.val v % 2^k))
  | n+1,t,d =>
    let e := project t d
    d.valid e t && check k ok n (t+1) e

/-- For these transitions the half-line through b follows Rule 30.
All cells above b are unrestricted, independently on every row. -/
def Keep (y : Nat → Row) (s n : Nat) (b : Int) :=
  ∀ i<n, ∀ j≤b, y (s+i+1) j=Rule30.step (y (s+i)) j

def Clear (y : Nat → Row) (s n : Nat) (b : Int) :=
  ∀ i<n, ∀ m : Nat, ¬hit (y (s+i)) (b-41*↑m)

def Seen (x : Row) (b : Int) (t w z : Nat) :=
  Lower x b t ∧ Has x (b+1) w z

set_option Elab.async false
variable {x : Row} {y : Nat → Row} {b j : Int} {s t n k m z w : Nat} {d : Stage}
  {ok : Nat → Bool}

theorem ordinary (x : Row) (s n : Nat) (b : Int) : Keep (run x) s n b :=
  fun _ _ _ _ => rfl

theorem Keep.cut (h : Keep y s n b) {r : Nat} (l : r+k≤n) (e : j≤b) :
    Keep y (s+r) k j := by
  intro i p u q
  rw [Nat.add_assoc s r i]
  exact h (r+i) (by omega) u (by omega)

theorem Clear.append (h : Clear y s n b) (q : Clear y (s+n) k b) : Clear y s (n+k) b := by
  intro i l m
  by_cases r : i<n
  · exact h _ r m
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  rw [←Nat.add_assoc]
  exact q p (by omega) m

theorem verified (r : Keep y s n (b+↑d.width)) (l : Lower (y s) b t)
    (p : d.holds (y s) b) (q : check k ok n t d=true) :
    Clear y s n b ∧ ∃ z, ok z=true ∧ Seen (y (s+n)) b (t+n) k z := by
  induction n generalizing s t d with
  | zero =>
    obtain ⟨v,hv,u⟩ := p
    rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    refine ⟨fun _ a => by omega,_,q.2 v hv,l,?_⟩
    intro i a
    rw [Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and]
    exact u i (by omega)
  | succ n ih =>
    let e := project t d
    have v : d.valid e t=true ∧ check k ok n (t+1) e=true :=
      Bool.and_eq_true _ _ |>.mp q
    obtain ⟨a,f,h⟩ := Stage.advance l p v.1
    have w : e.width≤d.width := by
      have z := v.1
      rw [Stage.valid,Bool.and_eq_true,decide_eq_true_eq] at z
      exact z.1
    have eq (i : Int) (g : i≤b+↑d.width) : y (s+1) i=Rule30.step (y s) i :=
      r 0 (by omega) _ g
    have f' : Lower (y (s+1)) b (t+1) := by
      intro i
      rw [eq _ (by omega),f]
    have h' : e.holds (y (s+1)) b := by
      obtain ⟨z,m,c⟩ := h
      exact ⟨z,m,fun i g => by rw [eq _ (by omega)];exact c i g⟩
    obtain ⟨c,z,o,u⟩ := ih (r.cut (r:=1) (by omega) (by omega)) f' h' v.2
    rw [show n+1=1+n by omega]
    refine ⟨Clear.append ?_ c,z,o,?_⟩
    · intro i g m
      rw [show i=0 by omega,Nat.add_zero]
      cases m with
      | zero => simpa using a
      | succ m => exact l.far m
    rwa [←Nat.add_assoc,←Nat.add_assoc]

theorem transmit (r : Keep y s n (b+↑d.width)) (l : Lower (y s) b t)
    (p : d.holds (y s) b) (q : check k (· == z) n t d=true) :
    Clear y s n b ∧ Seen (y (s+n)) b (t+n) k z := by
  obtain ⟨h,w,e,g⟩ := verified r l p q
  have u : w=z := beq_iff_eq.mp e
  subst w
  exact ⟨h,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen

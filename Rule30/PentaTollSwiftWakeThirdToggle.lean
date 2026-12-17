import Rule30.PentaTollSwiftWakeThirdBorrow

/-!
After its seven-tick transient the single missing borrow changes
every later upper sample. The low digits remain exactly on their
original trajectories and the raw NOR flag still tests zero.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {x : Row} {s t : Nat}

theorem Borrow.reset (q : Borrow x s) (g : Settled x) (p : s+7≤t) :
    trial x s t 842462=false ∧ trial x s t 842463=(!ray x t 842463) := by
  have r := q.1
  have a (v : Nat) (l : s<v) :
      trial x s (v+1) 842462=(ray x v 842461 ^^ (ray x v 842461 || trial x s v 842462)) ∧
      trial x s (v+1) 842463=(ray x v 842461 ^^ (trial x s v 842462 || trial x s v 842463)) := by
    rw [trialStep _ _ (by omega),trialStep x 842463 (by omega),
      show (842462:Int)-2=842460 by decide,show (842462:Int)-1=842461 by decide,
      show (842463:Int)-2=842461 by decide,show (842463:Int)-1=842462 by decide,
      west _ _ _ _ (by decide),g.rule (by omega),q.restored g l]
    exact ⟨rfl,rfl⟩
  induction p with
  | refl =>
    rw [(a (s+6) (by omega)).1,(a (s+6) (by omega)).2,
      q.disturbed g 6 (by decide) (by decide),(q.shape g).2.2.1,(q.shape g).2.2.2]
    simp
  | @step t l ih =>
    have hl : s+7≤t := l
    have z : ray x t 842462=false := g.2.2.2 _ (by omega)
    rw [(a t (by omega)).1,(a t (by omega)).2,ih.1,ih.2,advance,
      show (842463:Int)-2=842461 by decide,show (842463:Int)-1=842462 by decide,z]
    simp [localRule]

theorem Borrow.wall (q : Borrow x s) (g : Settled x) (p : s+28≤t) :
    trial x s t 842464=true := by
  have r := q.1
  have turn (u : Nat) (l : s+7≤u) :
      trial x s (u+1) 842464=(!ray x u 842463 || trial x s u 842464) := by
    rw [trialStep _ _ (by omega),show (842464:Int)-2=842462 by decide,
      show (842464:Int)-1=842463 by decide,(q.reset g l).1,(q.reset g l).2]
    simp [localRule]
  have a (u : Nat) (l : s+7≤u) (h : ray x u 842463=false) (v : u<t) :
      trial x s t 842464=true := by
    have after (d : Nat) : trial x s (u+1+d) 842464=true := by
      induction d with
      | zero => rw [Nat.add_zero,turn _ l,h];rfl
      | succ d ih => rw [←Nat.add_assoc,turn _ (by omega),ih,Bool.or_true]
    simpa [show u+1+(t-(u+1))=t by omega] using after (t-(u+1))
  by_cases h : ray x (t-21) 842463=false
  · exact a _ (by omega) h (by omega)
  apply a (t-21+20) (by omega) _ (by omega)
  rw [g.flip (by omega),show ray x (t-21) 842463=true by cases z : ray x (t-21) 842463 <;> simp_all]
  rfl

theorem Borrow.aligned (q : Borrow x s) (g : Settled x) :
    Aligned (trial x s) (!mode x) (s+28) := by
  intro t l
  have r := q.1
  have h := g.aligned t (by omega)
  refine ⟨(west _ _ _ _ (by decide)).trans h.1,(west _ _ _ _ (by decide)).trans h.2.1,
    (q.restored g (by omega)).trans h.2.2.1,(q.reset g (by omega)).1,?_,q.wall g l,?_,?_⟩
  · rw [(q.reset g (by omega)).2,g.saved (by omega)]
    simp [channel]
  · rw [trialStep _ _ (by omega),show (842465:Int)-1=842464 by decide,q.wall g l]
    simp [localRule]
  rw [trialStep _ _ (by omega),show (842466:Int)-2=842464 by decide,q.wall g l]
  simp [localRule]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third

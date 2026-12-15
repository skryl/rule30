import Rule30.CompassCaliperPanel

/-!
A first strict record via only two current-row cellular scans.
Report the gap modulo seven. The absolute strobe, contact depth
and tape length need no registers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open CTS (Program)
open Queue (panel data)
open ForwardTandem (blank Aligned)

inductive Record (d : Nat) : View → View → Nat → Prop
  | stop {a b} : Check (follow d a) true b → Record d a b 1
  | next {a b c h} : Check (follow d a) false b →
      Record d b c h → Record d a c ((h+1)%7)

variable {d s t j m n u v : Nat} {p : Program} {a b c : View} {r : Int}

theorem Record.unique (g : Record d a b u) (h : Record d a c v) : b=c ∧ u=v := by
  induction g generalizing c v with
  | stop x =>
    cases h with
    | stop y => exact ⟨(x.unique y).2,rfl⟩
    | next y _ => have := (x.unique y).1;contradiction
  | next x _ ih =>
    cases h with
    | stop y => have := (x.unique y).1;contradiction
    | next y z =>
      obtain rfl := (x.unique y).2
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem walk (p : Program) (pos : 0<t) (e : r< -2)
    (z : blank ((panel p).stream (s+t)) r=true)
    (g : ∀ k, 0<k → k<t → blank ((panel p).stream (s+k)) r=false) :
    Record (data p).length (holding p s r) (deck p (s+t)) (t%7) := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    by_cases u : t=0
    · subst t
      apply Record.stop
      rw [move]
      exact fresh p (by omega) e z
    have k := g 1 (by omega) (by omega)
    have f := still p (Nat.succ_pos s) e k
    rw (occs := .pos [1]) [←move] at f
    rw [show s+(t+1)=s+1+t by omega,show (t+1)%7=(t%7+1)%7 by omega]
    refine .next f (ih (by omega) ?_ ?_)
    · rw [show s+1+t=s+(t+1) by omega];exact z
    intro i a b
    rw [Nat.succ_eq_add_one,Nat.add_assoc]
    exact g _ (by omega) (by omega)

theorem hop (p : Program) {s : Nat} (e : s=2^j*(2*m+1)) :
    Record (data p).length (deck p s) (deck p (s+2^j)) (2^j%7) := by
  have h : 0<s := by rw [e];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have f : Aligned p (fun t => (panel p).stream (s+t)) ⟨0,ray p s⟩ s :=
    ⟨h,by intro t;rw [show (0:Nat)+t=t by omega],high p h⟩
  apply walk p (Nat.two_pow_pos j) (high p h).1
  · simpa using f.new e
  intro k pos lt
  simpa using f.before e k pos lt

end Rule30.Rotor.Front.Pair.Compass.Caliper

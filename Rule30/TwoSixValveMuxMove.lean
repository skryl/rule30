import Rule30.TwoSixValveMuxPanel

/-!
A writer transition driven by the four-port line and the
six target rays. The original phase field is retained in the
statement to compare traces. Neither the trigger nor the new
skewed phases use it.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Pipe (Port)
open Scout (Found Line)

def Clock (s : Board) (u : Port) (r : Tape) :=
  0<u.width ∧ ∃ a, u.now=a+u.width ∧ Pipe.Locked s u.phase u.width a ∧ Locked s r u.width a

def Move (s : Board) (u : Port) (r : Tape) (lag d : Nat) (v : Port) (q : Tape) :=
  ∃ z, Found s (u.width+6) z ∧
    let b := max (u.now+lag) z.now
    let x := fun k => Scout.taps s z (b+k)
    ∃ n, Boot.First (compare x r u.width d) n ∧
      v=Scout.join s z u (b+n) ∧ q=fresh x r u.width (n+3)

variable {s : Board} {u v : Port} {r q : Tape} {lag d b i n a : Nat} {z : Line}

theorem refresh_at (h : Calibrated s) (f : Found s (i+6) z) :
    fresh (fun k => Scout.taps s z (b+k)) r i n=fresh (physical s b) r i n := by
  funext j
  unfold fresh
  split
  · rfl
  split
  next l =>
    have e : (fun k => Scout.taps s z (b+k) j)=(fun k => physical s b k j) :=
      funext fun k => f.signal h _ _ (by omega)
    rw [e]
  rfl

theorem Clock.start {m : Nat} {p : Ray.Table m} {c : Ray.State m} {w : Pipe.Unit m}
    (h : Calibrated s) (e : Scout.Prime s p c w) :
    ∃ r, Clock s w.port r ∧
      let key := Log.input p c
      ∃ z, Found s key.length z ∧ Boot.Prepared s (Rail.tape key) w.port.width z r ∧
        ∃ t, Boot.First (Boot.sync s z r key w.port.width) t ∧ w.port.now=z.now+t := by
  obtain ⟨z,r,f,y,t,g,l,a,u,x⟩ := Boot.launch h e
  obtain ⟨_,b,_⟩ := (Scout.Prime.initial h e).record
  obtain ⟨j,_,m,_⟩ := b.anchor
  refine ⟨r,⟨?_,a,u,?_,x⟩,z,f,y,t,g,l⟩
  · rw [m];exact Nat.lt_of_lt_of_le (by decide) b.enough
  rw [m] at u ⊢
  simp only [Pipe.station] at u ⊢
  rw [show a=j by omega]
  intro k p
  simp only [if_pos p]

theorem Clock.compare_eq (h : Calibrated s) (g : Clock s u r)
    (f : Found s (u.width+6) z) (l : u.now≤b) :
    compare (fun k => Scout.taps s z (b+k)) r u.width d=Scout.hit s z u b d := by
  obtain ⟨p,a,t,x,y⟩ := g
  exact funext (found f h y x (by omega) p d)

theorem Move.old (h : Calibrated s) (g : Clock s u r) (e : Move s u r lag d v q) :
    Scout.Move s u lag d v := by
  obtain ⟨z,f,n,x,l,_⟩ := e
  rw [g.compare_eq h f (by omega)] at x
  exact ⟨z,f,n,x.1,x.2,l⟩

theorem Clock.next (h : Calibrated s) (g : Clock s u r) (e : Scout.Move s u lag d v) :
    ∃ q, Move s u r lag d v q ∧ Clock s v q := by
  obtain ⟨z,f,n,x,y,l⟩ := e
  let b := max (u.now+lag) z.now
  let X := fun k => Scout.taps s z (b+k)
  have t : u.now≤b := by unfold b;omega
  have m : Boot.First (compare X r u.width d) n := by
    rw [show compare X r u.width d=Scout.hit s z u b d from g.compare_eq h f t]
    exact ⟨x,y⟩
  refine ⟨fresh X r u.width (n+3),⟨_,f,n,m,l,rfl⟩,?_⟩
  have u' : u.width≤n := by
    by_cases p : n<u.width
    · exact False.elim (Bool.noConfusion (x.symm.trans ((f.hit h _ _ _).trans (Pipe.cold p))))
    omega
  obtain ⟨p,a,k,j,w⟩ := g
  obtain ⟨d',n'⟩ := Nat.exists_eq_add_of_le u'
  rw [Nat.add_comm] at n'
  subst n
  rw [f.hit h] at x
  obtain ⟨_,e⟩ := (Pipe.trial p d').mp x
  change Pipe.Locked s u.phase u.width (b+d') at e
  have c : compare (physical s b) r u.width d (d'+u.width)=true := by
    rw [writer h w j (by omega) p];exact x
  have v' := retained h w (by omega) c
  change v=Scout.join s z u (b+(d'+u.width)) at l
  rw [l,f.join h,←Nat.add_assoc,Pipe.assemble e]
  refine ⟨Nat.zero_lt_succ _,b+d',rfl,?_,?_⟩
  · intro k l
    simp only [Pipe.station] at l ⊢
    rw [if_pos l]
  unfold X
  rw [refresh_at h f,Nat.add_assoc]
  exact v'

end Rule30.Two.Six.Valve.Mux

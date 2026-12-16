import Rule30.DoubleRelayBobbinEdgePattern

/-! Distinct consecutive highs are at distance one or two exactly
at a rising edge. A gap of nine identifies the falling edge. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false
set_option maxHeartbeats 1200000

def Gap (x : Nat → Bool) (a r : Nat) :=
  0<r ∧ x a=true ∧ x (a+r)=true ∧ ∀i,0<i → i<r → x (a+i)≠true

structure Plan (n d r : Nat) : Prop where
  pos : 0<r
  bound : d+r≤16*n
  high : d+r<16*n → Hit n (d+r)
  none : ∀i,0<i → i<r → ¬Hit n (d+i)
  near : r≤2 ↔ d+r=16*n
  far : r=9 ↔ d+8=8*n

theorem plan (n d : Nat) (h : Hit n d) (l : d<16*n) : ∃r,Plan n d r := by
  rcases h with h|h|⟨a,b|b⟩
  · by_cases g : d+8<8*n
    · exact ⟨8,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
    exact ⟨9,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
  · by_cases g : d+4<12*n
    · exact ⟨4,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
    exact ⟨5,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
  · by_cases g : d+5<16*n
    · exact ⟨5,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
    exact ⟨2,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
  by_cases g : d+3<16*n
  · exact ⟨3,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩
  exact ⟨1,by constructor <;> (try unfold Hit) <;> intros <;> omega⟩

variable {n : Nat} {x : Nat → Bool}

theorem unique {a r s : Nat} (h : Gap x a r) (g : Gap x a s) : r=s := by
  have e : ¬r<s := fun e => g.2.2.2 _ h.1 e h.2.2.1
  have f : ¬s<r := fun f => h.2.2.2 _ g.1 f g.2.2.1
  omega

theorem schedule (h : 0<n) (g : Trace n x) (k d : Nat)
    (l : d<16*value grow n k) (e : x (clock grow n k+d)=true) :
    ∃r,Gap x (clock grow n k+d) r ∧ Plan (value grow n k) d r := by
  obtain ⟨r,p⟩ := plan _ _ ((pattern g k d l).mp e) l
  have a := p.bound
  refine ⟨r,⟨p.pos,e,?_,?_⟩,p⟩
  · rw [Nat.add_assoc]
    by_cases b : d+r<16*value grow n k
    · exact (pattern g k _ b).mpr (p.high b)
    rw [show d+r=16*value grow n k by omega,←clock]
    have u := positive n (k+1) h
    have y := block g (k+1) 0 (by omega) (by decide)
    rw [Nat.add_zero,decide_eq_true (by omega)] at y
    exact y
  intro i q z
  rw [ne_eq,Nat.add_assoc,pattern g k (d+i) (by omega)]
  exact p.none i q z

theorem identify (h : 0<n) (g : Trace n x) (a r : Nat) (e : Gap x a r) :
    ∃k,(r≤2 ↔ a+r=clock grow n (k+1)) ∧ (r=9 ↔ a+8=middle n k) := by
  obtain ⟨k,l,b⟩ := interval h (a+1) (by omega)
  have q := b
  rw [clock] at q
  have u := e.2.1
  have w : clock grow n k+(a-clock grow n k)=a := by omega
  obtain ⟨s,f,p⟩ := schedule h g k (a-clock grow n k) (by omega) (by rw [w];exact u)
  rw [w] at f
  have z := unique e f
  subst s
  refine ⟨k,?_,?_⟩
  · rw [clock,p.near]
    omega
  rw [middle,p.far]
  omega

end Rule30.DoubleRelay.Bobbin.Eight.Edge

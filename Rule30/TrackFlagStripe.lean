import Rule30.CompassPulseMask

/-! A long high followed by a low at one stationary site forces
a triangular alternating region to its west. Four alternating outputs
identify their leftmost input. This lets us recover the boundary of
the region on the initial row, regardless of the unobserved exterior. -/
namespace Rule30.TrackFlag.Stripe
open Ruler (frame origin)
open Rotor.Front.Pair.Compass.Pulse (update)
set_option Elab.async false
set_option maxHeartbeats 1800000

def parity (n : Nat) := decide (n%2=0)

theorem flip (n : Nat) : parity (n+1)=(!parity n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

def high (x : Row) (c : Int) (n : Nat) :=
  (∀j≤n,run x j c=true) ∧ run x (n+1) c=false

theorem triangle {x : Row} {c : Int} {n : Nat} (g : high x c n) :
    (∀j≤n,x (c-↑j)=parity j) ∧ x (c-↑(n+1:Nat))=parity n := by
  induction n generalizing x with
  | zero =>
    have e : x c=true := g.1 0 (by omega)
    have h : step x c=false := g.2
    rw [step,localRule,e,Bool.true_or,Bool.xor_true,Bool.not_eq_false'] at h
    exact ⟨fun j a => by rw [show j=0 by omega,Int.natCast_zero,Int.sub_zero,e];rfl,h⟩
  | succ n ih =>
    have e : x c=true := g.1 0 (by omega)
    have q : high (step x) c n := by
      have v (j : Nat) : run (step x) j=run x (1+j) := (run_add x 1 j).symm
      exact ⟨fun j a => by rw [v];exact g.1 _ (by omega),by rw [v,Nat.add_comm 1];exact g.2⟩
    obtain ⟨a,b⟩ := ih q
    have left (j : Nat) (r : (x (c-↑j) || x (c-↑j+1))=true) :
        x (c-↑(j+1:Nat))=(!step x (c-↑j)) := by
      rw [step,localRule,r,Bool.xor_true,Bool.not_not,show c-↑(j+1:Nat)=c-↑j-1 by omega]
    have all (j : Nat) (u : j≤n+1) :
        x (c-↑j)=parity j ∧ (x (c-↑j) || x (c-↑j+1))=true := by
      induction j with
      | zero => simp [e,parity]
      | succ j hj =>
        obtain ⟨p,r⟩ := hj (by omega)
        rw [left j r,a _ (by omega),flip,show c-↑(j+1:Nat)+1=c-↑j by omega,p]
        cases parity j <;> decide
    exact ⟨fun j u => (all j u).1,by rw [left _ (all _ (by omega)).2,b,flip]⟩

def phase (x : Row) (d : Int) (t L : Nat) :=
  (∀j≤L,frame x t (d+↑j)=parity (t+j)) ∧ frame x t (d-1)=parity t

variable {x : Row} {d : Int} {t L : Nat}

theorem born (g : high (run x t) (d+↑(t+L:Nat)) L) (e : (t+L)%2=0) :
    phase x d t L := by
  obtain ⟨h,z⟩ := triangle g
  constructor
  · intro j a
    rw [frame,show d+↑j+↑t=d+↑(t+L:Nat)-↑(L-j:Nat) by omega,h _ (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [parity,decide_eq_true_eq]
    omega
  rw [frame,show d-1+↑t=d+↑(t+L:Nat)-↑(L+1:Nat) by omega,z]
  apply Bool.eq_iff_iff.mpr
  simp only [parity,decide_eq_true_eq]
  omega

private theorem invert (a b c d e f p : Bool) :
    localRule a b c=p → localRule b c d=(!p) → localRule c d e=p →
    localRule d e f=(!p) → a=(!p) := by
  revert a b c d e f p
  decide +kernel

theorem opposite (g : phase x d t L) (h : 1≤L) :
    (frame x t d || frame x t (d+1))=true := by
  have a := g.1 0 (by omega)
  have b := g.1 1 h
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at a
  rw [Int.natCast_one,flip] at b
  rw [a,b]
  cases parity t <;> decide

theorem back (g : phase x d (t+1) L) (l : 4≤L) : phase x d t (L-3) := by
  have atSite (j : Nat) (r : j≤L) :
      localRule (frame x t (d+↑j)) (frame x t (d+↑(j+1:Nat)))
        (frame x t (d+↑(j+2:Nat)))=parity (t+1+j) := by
    have v := g.1 j r
    rw [update,show d+↑j+1=d+↑(j+1:Nat) by omega,show d+↑j+2=d+↑(j+2:Nat) by omega] at v
    exact v
  have a (j : Nat) (r : j≤L-3) : frame x t (d+↑j)=parity (t+j) := by
    have u := atSite j (by omega)
    have v := atSite (j+1) (by omega)
    have w := atSite (j+2) (by omega)
    have z := atSite (j+3) (by omega)
    rw [show t+1+(j+1)=t+1+j+1 by omega,flip] at v
    rw [show t+1+(j+2)=t+1+j+1+1 by omega,flip,flip,Bool.not_not] at w
    rw [show t+1+(j+3)=t+1+j+1+1+1 by omega,flip,flip,Bool.not_not,flip] at z
    have q := invert _ _ _ _ _ _ _ u v w z
    rwa [show t+1+j=t+j+1 by omega,flip,Bool.not_not] at q
  have f := a 0 (by omega)
  have b := a 1 (by omega)
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at f
  rw [Int.natCast_one,flip] at b
  have m : (frame x t d || frame x t (d+1))=true := by rw [f,b];cases parity t <;> decide
  have p := g.2
  rw [update,Int.sub_add_cancel,show d-1+2=d+1 by omega,m,Bool.xor_true,flip] at p
  exact ⟨a,Bool.not_inj p⟩

theorem root (g : phase x d t L) (l : 3*t+1≤L) : x (d-1)=true ∧ x d=true := by
  induction t generalizing L with
  | zero =>
    have b := g.1 0 (by omega)
    have a := g.2
    rw [origin] at a
    rw [origin,Int.natCast_zero,Int.add_zero] at b
    exact ⟨a,b⟩
  | succ t ih => exact ih (back g (by omega)) (by omega)

theorem next (g : phase x d t L) (h : 2≤L) : phase x d (t+1) (L-2) := by
  constructor
  · intro j a
    rw [update,show d+↑j+1=d+↑(j+1:Nat) by omega,show d+↑j+2=d+↑(j+2:Nat) by omega,
      g.1 _ (by omega),g.1 _ (by omega),g.1 _ (by omega),
      show t+1+j=t+j+1 by omega,show t+(j+1)=t+j+1 by omega,
      show t+(j+2)=t+j+1+1 by omega,flip (t+j+1),flip (t+j)]
    cases parity (t+j) <;> decide
  rw [update,Int.sub_add_cancel,show d-1+2=d+1 by omega,opposite g (by omega),g.2,Bool.xor_true,flip]

theorem sustain (g : phase x d 0 L) (n : Nat) (h : 2*n≤L) :
    phase x d n (L-2*n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [show L-2*(n+1)=L-2*n-2 by omega]
    exact next (ih (by omega)) (by omega)

theorem column (g : phase x d 0 L) (h : 2*(t+1)≤L) (q : t%2=0) :
    high x (d+↑t) t := by
  constructor
  · intro j a
    have v := (sustain g j (by omega)).1 (t-j) (by omega)
    rw [frame,show d+↑(t-j:Nat)+↑j=d+↑t by omega,parity,Nat.add_sub_of_le a] at v
    exact v.trans (decide_eq_true q)
  have e := (sustain g (t+1) h).2
  rw [frame,show d-1+↑(t+1:Nat)=d+↑t by omega,parity] at e
  exact e.trans (decide_eq_false (by omega))

theorem window (g : phase x d 0 (10*t+2)) (e : t%2=0) :
    high (run x t) (d+↑(t+4*t:Nat)) (4*t) := by
  have q := column (t:=t+4*t) g (by omega) (by omega)
  exact ⟨fun j a => by rw [←run_add];exact q.1 _ (by omega),by
    rw [←run_add,←Nat.add_assoc];exact q.2⟩

theorem boundary (g : high (run x t) (d+↑(t+4*t:Nat)) (4*t))
    (e : t%2=0) (h : 0<t) : x (d-1)=true ∧ x d=true :=
  root (born g (by omega)) (by omega)

end Rule30.TrackFlag.Stripe

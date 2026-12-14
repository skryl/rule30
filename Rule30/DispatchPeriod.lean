import Rule30.DispatchRead

/-!
Each finite experiment uses two blank tails, including every later
sample after a comparison at a write site. An ultimately periodic
program also gives a single infinite experiment with periodic tails.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler

def Agree (p : Plan) (i : Nat) (q : Plan) (j : Nat) :=
  ∀ t, second (i+t)=second (j+t) ∧ datum p (i+t)=datum q (j+t)

variable {p q : Plan} {i j : Nat}

private theorem suffix (h : Agree p i q j) (d : Nat) :
    supply p i d=supply q j d := by
  induction d using Nat.strongRecOn generalizing i j with
  | ind d ih =>
    have e := h 0
    simp only [Nat.add_zero] at e
    match d with
    | 0 => rw [supply,supply,e.1]
    | 1 => rw [supply,supply,e.1]
    | k+2 =>
      have a : Agree p (i+1) q (j+1) := by
        intro t
        rw [show i+1+t=i+(t+1) by omega,show j+1+t=j+(t+1) by omega]
        exact h _
      have b := h 1
      conv => lhs; rw [supply]
      conv => rhs; rw [supply]
      rw [ih _ (by omega) h,ih k (by omega) h,b.1,b.2]
      split
      · rfl
      rw [ih _ (by omega) a]

theorem material_eq (h : Agree p i q j) (d : Nat) :
    material p i d=material q j d := by
  have e := h 0
  simp only [Nat.add_zero] at e
  rw [material,material,e.1,e.2,suffix h]

private theorem following (p : Plan) (m l : Nat)
    (rep : ∀ n, m≤n → p (n+l)=p n) : Agree p (2*(m+l)) p (2*m) := by
  intro t
  have h : second (2*(m+l)+t)=second (2*m+t) := by
    unfold second
    rw [show (2*(m+l)+t)%2=(2*m+t)%2 by omega]
  refine ⟨h,?_⟩
  rw [datum,datum,h,show (2*(m+l)+t)/2=(2*m+t)/2+l by omega,rep _ (by omega)]

theorem common (p : Plan) (m l : Nat) (pos : 0<l)
    (rep : ∀ n, m≤n → p (n+l)=p n) :
    ∃ (cut : Int) (d : Nat), 0<d ∧ ∀ s,
      (∀ j<cut, computer p s (j-d)=computer p false j) ∧
      (∀ j, 763≤j → computer p s j=false) := by
  have e : Pulse.eventuallyRepeats (computer p false) := by
    apply Pulse.half_period (date (m+l)) (date m) (2954*l)
      (-688-2954*↑(m+l:Nat)) (by omega)
    intro j lo
    let k := j-(1769-2954*↑(m+l:Nat))
    have b : k< -2457 := by unfold k;omega
    have u := (ready p false (m+l)).2 _ b
    have v := (ready p false m).2 _ b
    rw [checkpoint,shift,show k+(1769-2954*↑(m+l:Nat))=j by unfold k;omega] at u
    rw [checkpoint,shift,show k+(1769-2954*↑m)=j+↑(2954*l:Nat) by unfold k;omega] at v
    rw [u,v,material_eq (following p m l rep)]
  obtain ⟨a,d,h,e⟩ := e
  refine ⟨min a 0,d,h,fun s => ⟨fun j lo => ?_,support p s⟩⟩
  rw [same p s false _ (by omega),e _ (by omega)]

def finite (p : Plan) (s : Bool) (n : Nat) : Row := fun j =>
  if j< -688-2954*n then false else computer p s j

theorem patch (p : Plan) (s : Bool) (n : Nat) (j : Int)
    (outside : j< -688-2954*n ∨ 763≤j) : finite p s n j=false := by
  rw [finite]
  split
  · rfl
  exact support _ _ _ (by omega)

theorem replay (p : Plan) (s : Bool) {k n : Nat} (le : k≤n) :
    run (finite p s n) (date k) (site k+34)=address p s k := by
  refine Eq.trans ?_ (orbit p s k).1
  apply light_cone
  intro j lo _
  exact if_neg (by unfold date site at lo;omega)

theorem record (p : Plan) (s : Bool) {k n : Nat} (lt : k<n)
    (j : Int) (lo : site k-322≤j) :
    run (finite p s n) (date k+1231) j=snapshot p s k j := by
  apply light_cone
  intro h a _
  exact if_neg (by unfold site at lo;unfold date at a;omega)

theorem compare_replay (p : Plan) (s : Bool) {k r n : Nat} (lt : k+r<n) (b g : Bool) :
    run (options k (run (finite p s n) (date k+1231)) b g)
        (1109+2340*r) (site k-580-614*r)=
      execute p (k+1) (select (address p s k) g b) r := by
  refine Eq.trans ?_ (reads p s k b g r)
  apply light_cone
  intro j lo _
  rw [test,options,options]
  split
  · rfl
  split
  · rfl
  apply light_cone
  intro i h _
  exact if_neg (by unfold site at lo;unfold date at h;omega)

end Rule30.Rotor.Front.Pair.Dispatch

import Rule30.DoubleRelayFreshPairPort

/-!
A physical trace with any subset of the allowed tests. Between
tests the row takes ordinary Rule 30 steps. At a test only site
−301 changes. The schedule supplies no station values.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Serial (writeTime seenTime returnTime)
set_option Elab.async false

abbrev Mask := Nat → Bool
def change (b : Bool) (x : Row) := if b then flip x else x
def date (n : Nat) := writeTime n+6562
def tick (b : Mask) (t : Nat) :=
  if t<663 then false else decide ((t-663)%6566=6562) && b ((t-663)/6566)
def span (x : Row) (b : Bool) (u : Nat) :=
  if u<6562 then run x u else run (change b (run x 6562)) (u-6562)
def row (x : Row) (b : Mask) : Nat → Row
  | 0 => run x 663
  | n+1 => span (row x b n) (b n) 6566
def film (x : Row) (b : Mask) (t : Nat) :=
  if t<663 then run x t else span (row x b ((t-663)/6566)) (b ((t-663)/6566)) ((t-663)%6566)

theorem time (n u : Nat) (h : u<6566) :
    (writeTime n+u-663)/6566=n ∧ (writeTime n+u-663)%6566=u := by
  unfold writeTime;omega

theorem window (x : Row) (b : Mask) (n u : Nat) (l : u<6566) :
    film x b (writeTime n+u)=span (row x b n) (b n) u := by
  rw [film,if_neg (by unfold writeTime;omega),(time n u l).1,(time n u l).2]

theorem trigger (b : Mask) (n u : Nat) (l : u<6566) :
    tick b (writeTime n+u)=(decide (u=6562) && b n) := by
  rw [tick,if_neg (by unfold writeTime;omega),(time n u l).1,(time n u l).2]

theorem cover (t : Nat) (l : 663≤t) : ∃ n u,u<6566 ∧ t=writeTime n+u := by
  exact ⟨(t-663)/6566,(t-663)%6566,by omega,by unfold writeTime;omega⟩

theorem atRow (x : Row) (b : Mask) (n : Nat) :
    film x b (writeTime n)=row x b n := window _ _ _ 0 (by decide)

theorem next (x : Row) (b : Mask) (t : Nat) :
    film x b (t+1)=change (tick b (t+1)) (Rule30.step (film x b t)) := by
  by_cases l : t<663
  · rw [show film x b t=run x t by rw [film,if_pos l]]
    by_cases e : t+1<663
    · rw [film,if_pos e,tick,if_pos e];rfl
    rw [show t+1=writeTime 0+0 by unfold writeTime;omega,window _ _ _ _ (by decide),
      trigger _ _ _ (by decide),show t=662 by omega]
    rfl
  obtain ⟨n,u,k,rfl⟩ := cover t (by omega)
  rw [window _ _ _ _ k,Nat.add_assoc]
  by_cases e : u+1<6566
  · rw [window _ _ _ _ e,trigger _ _ _ e]
    by_cases h : u+1<6562
    · rw [span,if_pos h,span,if_pos (by omega),decide_eq_false (by omega)]
      rfl
    rw [span,if_neg h]
    by_cases p : u+1=6562
    · rw [decide_eq_true p,span,if_pos (by omega),p,Nat.sub_self,run,←p,run]
      rfl
    rw [span,if_neg (by omega),decide_eq_false p,
      show u+1-6562=u-6562+1 by omega,run]
    rfl
  rw [show writeTime n+(u+1)=writeTime (n+1)+0 by unfold writeTime;omega,
    window _ _ _ _ (by decide),trigger _ _ _ (by decide),show u=6565 by omega]
  rfl

theorem oneCell (x : Row) (b : Mask) (t : Nat) (j : Int) :
    film x b (t+1) j≠Rule30.step (film x b t) j ↔
      j= -301 ∧ ∃ n,t+1=date n ∧ b n=true := by
  have h : tick b (t+1)=true ↔ ∃ n,t+1=date n ∧ b n=true := by
    constructor
    · by_cases l : t+1<663
      · rw [tick,if_pos l];simp
      obtain ⟨n,u,v,e⟩ := cover _ (by omega : 663≤t+1)
      rw [e,trigger _ _ _ v,Bool.and_eq_true,decide_eq_true_eq]
      exact fun ⟨a,g⟩ => ⟨n,by rw [a];rfl,g⟩
    rintro ⟨n,e,g⟩
    rw [e,date,trigger _ _ _ (by decide),g];rfl
  rw [next,←h,change]
  cases tick b (t+1) <;> simp [one]

theorem ordinary (x : Row) (t : Nat) : film x (fun _ => false) t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [next,ih];simp [change,tick,run]

def Allowed (f : Flow.Commands) (b : Mask) :=
  ∀ n,b n=true → ∃ e,f n=op e
def transition (f : Flow.Commands) (b : Mask) (n : Nat) (q : State) :=
  if b n then invertFirst (f n q) else f n q
def Proper (f : Flow.Commands) (b : Mask) (x : Row) (q : Nat → State) :=
  ∀ n,Flow.Gate f n (row x b n) (q n)

variable {f : Flow.Commands} {b : Mask} {x : Row} {q : Nat → State}

theorem valid (h : Flow.Gate f 0 (run x 663) (q 0)) (a : Allowed f b)
    (g : ∀ n,transition f b n (q n)=q (n+1)) : Proper f b x q := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [row,span,if_neg (by decide),←g,transition,change]
    by_cases l : b n=true
    · obtain ⟨e,k⟩ := a n l
      rw [if_pos l,if_pos l,k]
      exact rewrite ih k
    rw [if_neg l,if_neg l,←run_add]
    exact ih.next

theorem Proper.written (h : Proper f b x q) (n : Nat) :
    Flow.Gate f n (film x b (writeTime n)) (q n) := by rw [atRow];exact h n

theorem sent (x : Row) (b : Mask) (n : Nat) :
    film x b (returnTime n)=run (row x b n) 5903 := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,
    window _ _ _ _ (by decide)]
  rfl

theorem Proper.received (h : Proper f b x q) (n : Nat) :
    Pent.read (film x b (returnTime n))=q n := by
  rw [sent];exact (h n).arrival.2.readout

theorem Proper.shared {b' : Mask} {y : Row} {r : Nat → State}
    (h : Proper f b x q) (v : Proper f b' y r) (n : Nat) (j : Int) (l : j< -2) :
    film x b (returnTime n) j=film y b' (returnTime n) j := by
  rw [sent,sent];exact (h n).common (v n) j l

theorem Proper.pulse (h : Proper f b x q) (n u : Nat) (l : u<6566) (r : State) :
    (alarm r).fires (film x b (writeTime n+u)) ↔ u=455 ∧ q n=r := by
  rw [window _ _ _ _ l,span]
  split
  · rename_i e
    by_cases v : u≤455+4379
    · exact (h n).seen.window (by omega) v
    have g := (h n).next.seen
    rw [←run_add] at g
    exact iff_of_false (fun a => absurd ((g.window (by omega) (by omega)).mp a).1 (by omega))
      (by rintro ⟨a,_⟩;omega)
  rename_i e
  have g := (h (n+1)).seen
  rw [row,span,if_neg (by decide),←run_add] at g
  exact iff_of_false (fun a => absurd ((g.window (by omega) (by omega)).mp a).1 (by omega))
    (by rintro ⟨a,_⟩;omega)

theorem Proper.events (h : Proper f b x q) (r : State) (t : Nat) :
    (alarm r).fires (film x b t) ↔ ∃ n,t=seenTime n ∧ q n=r := by
  constructor
  · intro e
    by_cases v : t<663
    · rw [film,if_pos v] at e
      have g := (h 0).seen
      rw [row,←run_add] at g
      exact absurd ((g.window (by omega) (by omega)).mp e).1 (by omega)
    obtain ⟨n,u,l,rfl⟩ := cover t (by omega)
    obtain ⟨rfl,d⟩ := (h.pulse n u l r).mp e
    exact ⟨n,by unfold writeTime seenTime;omega,d⟩
  rintro ⟨n,rfl,g⟩
  rw [show seenTime n=writeTime n+455 by unfold seenTime writeTime;omega]
  exact (h.pulse _ _ (by decide) r).mpr ⟨rfl,g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit

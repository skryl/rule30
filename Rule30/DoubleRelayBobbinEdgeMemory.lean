import Rule30.DoubleRelayBobbinEdgeWindow

/-! Only the latest pending decision crosses an unbounded gap. The
transducer state contains an eighteen-bit shift register and a trit. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

abbrev Memory := Option Bool
abbrev Report := Option (Bool × Bool)

def retain (w : Window) (m : Memory) : Memory :=
  if send w then some (w 2) else if receive w then none else m

def deliver (w : Window) (m : Memory) : Report :=
  if receive w then m.map (fun b => (b,w (if b then 17 else 1))) else none

def memory (x : Nat → Bool) : Nat → Memory
  | 0 => none
  | t+1 => retain (window x t) (memory x t)

def eventAt (x : Nat → Bool) (t : Nat) :=
  deliver (window x t) (memory x t)

abbrev Reader := Window × Memory

def initial : Reader := (fun _ => false,none)

def feed (q : Reader) (b : Bool) : Reader × Report :=
  let w := slide q.1 b
  ((w,retain w q.2),deliver w q.2)

def machine (x : Nat → Bool) : Nat → Reader
  | 0 => initial
  | t+1 => (feed (machine x t) (x t)).1

theorem hardware (x : Nat → Bool) (t : Nat) :
    feed (machine x t) (x t)=((window x t,memory x (t+1)),eventAt x t) := by
  induction t with
  | zero => simp only [machine,initial,feed,startup,memory,eventAt]
  | succ t ih => rw [machine,ih,feed];simp only [sliding,eventAt,memory]

def Pending (x : Nat → Bool) (t : Nat) (b : Bool) :=
  ∃j<t,send (window x j)=true ∧ window x j 2=b ∧
    ∀q,j<q → q<t → send (window x q)≠true ∧ receive (window x q)≠true

theorem pending (x : Nat → Bool) (t : Nat) (b : Bool) :
    memory x t=some b ↔ Pending x t b := by
  induction t with
  | zero => simp [memory,Pending]
  | succ t ih =>
    rw [memory,retain]
    by_cases a : send (window x t)=true
    · rw [if_pos a,Option.some.injEq]
      constructor
      · exact fun e => ⟨t,by omega,a,e,by intros;omega⟩
      rintro ⟨j,l,_,e,z⟩
      by_cases h : j=t
      · rwa [←h]
      exact False.elim ((z t (by omega) (by omega)).1 a)
    rw [if_neg a]
    by_cases r : receive (window x t)=true
    · rw [if_pos r]
      constructor
      · intro e;contradiction
      rintro ⟨j,l,p,_,z⟩
      by_cases h : j=t
      · subst j;contradiction
      exact False.elim ((z t (by omega) (by omega)).2 r)
    rw [if_neg r,ih]
    constructor
    · rintro ⟨j,l,p,e,z⟩
      refine ⟨j,by omega,p,e,fun q f g => ?_⟩
      by_cases c : q=t
      · subst q;exact ⟨a,r⟩
      exact z _ f (by omega)
    rintro ⟨j,l,p,e,z⟩
    by_cases c : j=t
    · subst j;contradiction
    exact ⟨j,by omega,p,e,fun q f g => z _ f (by omega)⟩

theorem fires (x : Nat → Bool) (t : Nat) (a b : Bool) :
    eventAt x t=some (a,b) ↔
      receive (window x t)=true ∧ Pending x t a ∧ window x t (if a then 17 else 1)=b := by
  rw [eventAt,deliver,←pending]
  cases e : memory x t <;> cases u : receive (window x t) <;> simp_all

end Rule30.DoubleRelay.Bobbin.Eight.Edge

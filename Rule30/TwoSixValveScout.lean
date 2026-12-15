import Rule30.TwoSixValvePipeResult

/-!
An independent live address search. A line of equality gates,
driven by constant true, emits precisely the return pulses for
the already discovered sites. One additional candidate site
is compared on two consecutive pulses.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Pipe (live Locked)

structure Line where
  width : Nat
  sites : Nat → Int
  phases : Tape
  now : Nat

def Line.prev (u : Line) := if u.width=0 then 14 else u.sites (u.width-1)
def Line.read (s : Board) (u : Line) (j : Int) (n : Nat) := Pipe.live s j (u.now+n)

def wire (s : Board) (u : Line) : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => false
  | j+1, t+1 => wire s u j t && (Line.read s u (u.sites j) t == u.phases j)

def pulse (s : Board) (u : Line) (n : Nat) :=
  if n=0 then true else wire s u u.width n

structure Sound (s : Board) (u : Line) : Prop where
  good : Calibrated s
  sites : ∀ j<u.width, u.sites j=s.tap j
  ready : ∃ a, u.now=a+u.width ∧ Locked s u.phases u.width a

variable {s : Board} {u : Line} {i j a k : Nat}

theorem empty (l : k<i) : wire s u i k=false := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => rfl
    | succ k => rw [wire,ih (by omega),Bool.false_and]

theorem Sound.active (h : Sound s u) (l : i≤u.width) (k : Nat) :
    wire s u i (k+i)=true ↔ Locked s u.phases i (u.now+k) := by
  induction i with
  | zero => exact ⟨fun _ _ b => by omega,fun _ => rfl⟩
  | succ i ih =>
    rw [←Nat.add_assoc,wire,Bool.and_eq_true,beq_iff_eq,ih (by omega),
      h.sites _ (by omega),Line.read,←Nat.add_assoc]
    constructor
    · rintro ⟨a,b⟩ j t
      by_cases e : j=i
      · subst j;exact b
      exact a _ (by omega)
    exact fun g => ⟨fun _ t => g _ (by omega),g _ (by omega)⟩

theorem Sound.period (h : Sound s u) (t : Nat) :
    pulse s u t=true ↔ 2^u.width ∣ t := by
  by_cases e : t=0
  · subst t;exact ⟨fun _ => Nat.dvd_zero _,fun _ => rfl⟩
  rw [pulse,if_neg e]
  by_cases l : t<u.width
  · have p := Nat.lt_two_pow_self (n:=u.width)
    rw [empty l]
    exact iff_of_false (by decide) (fun a => by have := Nat.le_of_dvd (by omega) a;omega)
  obtain ⟨a,g,b⟩ := h.ready
  rw [←Nat.sub_add_cancel (Nat.le_of_not_lt l),h.active (Nat.le_refl _),g,
    show a+u.width+(t-u.width)=a+t by omega,Pipe.aligned h.good b,
    Nat.sub_add_cancel (Nat.le_of_not_lt l)]

def Adjacent (s : Board) (u : Line) (a b : Nat) :=
  pulse s u a=true ∧ a<b ∧ pulse s u b=true ∧
    ∀ n, a<n → n<b → pulse s u n=false

theorem Adjacent.unique {m n : Nat} (h : Adjacent s u a m) (g : Adjacent s u a n) : m=n := by
  rcases Nat.lt_trichotomy m n with l|l|l
  · exact False.elim (Bool.noConfusion (h.2.2.1.symm.trans (g.2.2.2 _ h.2.1 l)))
  · exact l
  exact False.elim (Bool.noConfusion (g.2.2.1.symm.trans (h.2.2.2 _ g.2.1 l)))

theorem Sound.adjacent (h : Sound s u) (g : pulse s u a=true) :
    Adjacent s u a (a+2^u.width) := by
  have v := (h.period _).mp g
  refine ⟨g,Nat.lt_add_of_pos_right (Nat.two_pow_pos _),
    (h.period _).mpr (Nat.dvd_add v (Nat.dvd_refl _)),?_⟩
  intro n l k
  apply Bool.eq_false_iff.mpr
  unfold Ne;rw [h.period]
  intro e
  have t : 2^u.width ∣ n-a := Nat.dvd_sub e v
  have := Nat.le_of_dvd (by omega : 0<n-a) t
  omega

end Rule30.Two.Six.Valve.Scout

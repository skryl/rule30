import Rule30.PentaInputRail

/-! One auxiliary marker follows the physical Tern head. Its update
reads the same site and the next site east, with no access to dates.
The clock range is fixed by the board. -/
namespace Rule30.Penta.Slant.Difference.Input.Rail
set_option Elab.async false

abbrev Phase := Nat × Nat
abbrev Trace := Int → Option Phase

def advance (l : Line) (p : Phase) : Phase :=
  if p.2=38 then ((p.1+1)%l.size,0) else (p.1,p.2+1)
def glides (p : Phase) := decide (8≤p.2 ∧ p.2<26)
def next (l : Line) (e : Bool) : Option Phase → Option Phase
  | none => none
  | some p => if glides p=e then some (advance l p) else none

def spot (i : Int) (p : Phase) : Trace := fun j => if j=i then some p else none
def cue (l : Line) : Nat → Trace
  | 0 => spot (-1) (0,0)
  | t+1 => fun j =>
    (next l false (cue l t j)).or (next l true (cue l t (j+1)))

def head (t : Nat) : Int := -1-18*↑(t/39)-↑(min 18 (t%39-8))
def phase (l : Line) (t : Nat) : Phase := ((t/39)%l.size,t%39)

variable (l : Line)

theorem mark (p : Phase) (i : Int) :
    (fun j => (next l false (spot i p j)).or (next l true (spot i p (j+1))))=
      spot (if glides p then i-1 else i) (advance l p) := by
  funext j
  by_cases a : j=i
  · subst j
    cases b : glides p <;>
      simp [spot,b,next,show i+1≠i by omega,show i≠i-1 by omega]
  by_cases b : j+1=i
  · cases z : glides p <;> simp [spot,b,next,z,a,show j=i-1 by omega,show i-1≠i by omega]
  cases z : glides p <;> simp [spot,b,next,z,a,show j≠i-1 by omega]

theorem stroll (t : Nat) :
    (if glides (phase l t) then head t-1 else head t)=head (t+1) := by
  unfold glides phase head
  simp only [decide_eq_true_eq]
  split <;> omega

theorem rolls (t : Nat) : advance l (phase l t)=phase l (t+1) := by
  simp only [advance,phase]
  by_cases b : t%39=38
  · rw [if_pos b,show (t+1)%39=0 by omega,show (t+1)/39=t/39+1 by omega,
      Nat.mod_add_mod]
  rw [if_neg b,show (t+1)%39=t%39+1 by omega,show (t+1)/39=t/39 by omega]

theorem whereAt (t : Nat) : cue l t=spot (head t) (phase l t) := by
  induction t with
  | zero =>
    rw [cue,phase,Nat.zero_div,Nat.zero_mod]
    rfl
  | succ t ih =>
    rw [cue,ih,mark,stroll,rolls]

theorem finite {t : Nat} {i : Int} {p : Phase} (e : cue l t i=some p) :
    p.1<l.size ∧ p.2<39 := by
  rw [whereAt,spot] at e
  split at e
  · cases e
    exact ⟨Nat.mod_lt _ (by have := l.large;omega),Nat.mod_lt _ (by decide)⟩
  contradiction

theorem unique {t : Nat} {i j : Int} {p q : Phase}
    (e : cue l t i=some p) (h : cue l t j=some q) : i=j ∧ p=q := by
  rw [whereAt,spot] at e h
  split at e <;> split at h <;> simp_all

theorem sourceMark (h : l.phase<l.size) (t : Nat) (i : Int) :
    cue l t i=some (l.phase,8) ↔ ∃k,t=l.send k ∧ i=l.source k := by
  rw [whereAt,spot]
  constructor
  · intro e
    split at e
    · rename_i w
      have b := Option.some.inj e
      have d : (t/39)%l.size=l.phase := congrArg Prod.fst b
      have g : t%39=8 := congrArg Prod.snd b
      have v := Nat.mod_add_div (t/39) l.size
      have z : t/39=l.block (t/39/l.size) := by
        unfold Line.block;omega
      refine ⟨t/39/l.size,by unfold Line.send;omega,?_⟩
      rw [w,head,Line.source];omega
    contradiction
  rintro ⟨k,rfl,rfl⟩
  rw [Line.send,head,phase,show (39*l.block k+8)/39=l.block k by omega,
    show (39*l.block k+8)%39=8 by omega,if_pos (by unfold Line.source;omega)]
  unfold Line.block
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

end Rule30.Penta.Slant.Difference.Input.Rail

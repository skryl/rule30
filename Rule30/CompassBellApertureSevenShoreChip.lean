import Rule30.CompassBellApertureSevenShoreRace
import Rule30.CompassBellApertureSevenWellFresh

/-!
A binary CTS following both growing ends of a Rule 30 row.
The tagged prefix ends at physical site 2. Its last digit can
generate a one head in either of two distinguished phases.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner Time datum marked Tape)
open Scan (Digit Line binary bit tag lag)

def cell (_ : Twist.Command) (_ : Time) (a b c : Digit) : Tape :=
  if !tag b && tag c then [datum 28 (binary (!bit c) true)]
  else if !tag a && tag b then [datum 28 (binary (localRule (!bit b) (bit b) (bit c)) true)]
  else if tag b && !tag c && !bit a && !bit b then marked (bit c)
  else [datum 28 (binary (localRule (bit a) (bit b) (bit c)) (tag b))]

def profile : Well.Profile := ⟨cell,fun _ => 28⟩
abbrev Device := Well.Engine profile
def machine : Device := Well.engine profile Spring.swap

theorem period : (scanner machine).program.size=260000 := by
  have h (σ : Device) : (scanner σ).program.size=σ.symbols.length*8 := rfl
  rw [h,show machine.symbols=Well.alphabet by rfl,Well.alphabetLength]

theorem port (b : Bool) : (Well.port machine b).val=b.toNat := by
  let t := scanner machine
  change (t.position 0 (Well.Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

def line (s : Row) (d : Nat) : Line := fun i =>
  binary (s (↑i-↑d)) (decide (i≤d+2))

structure Window (s : Row) (d m : Nat) : Prop where
  short : d+6≤m
  west : Fixed s (-↑d)
  east : ∀ i : Int, ↑m-↑d-2≤i → s i=false

def query (s : Row) := !s 1 && !s 2

def write (s : Row) (d i : Nat) : Tape :=
  if i=d+3 ∧ query s then marked (s 3)
  else [datum 28 (line (step s) (d+1) i)]

def report (s : Row) (d n : Nat) : Well.Event :=
  if d+3<n ∧ query s then some (s 3,false) else none

variable {s : Row} {d m : Nat}

theorem alternative (i : Int) : stripe (i-1)=(!stripe i) := by
  unfold stripe
  rcases (show i%2=0 ∨ i%2=1 by omega) with p|p
  · simp [p,show (i-1)%2≠0 by omega]
  simp [p,show (i-1)%2=0 by omega]

theorem Window.advance (h : Window s d m) : Window (step s) (d+1) (m+2) := by
  refine ⟨by have := h.short;omega,?_,?_⟩
  · intro i l
    rw [step,h.west _ (by omega),h.west _ (by omega),h.west _ (by omega),
      alternative,show stripe (i+1)=(!stripe i) by
        rw [←alternative];simp [stripe,show (i+1)%2=(i-1)%2 by omega]]
    cases stripe i <;> rfl
  intro i l
  rw [step,h.east _ (by omega),h.east _ (by omega),h.east _ (by omega)]
  rfl

theorem Window.quiet (h : Window s d m) (i : Nat) (u : m≤i+2) :
    line s d i=0 := by
  have := h.short
  rw [line,h.east _ (by omega),decide_eq_false (by omega : ¬i≤d+2)]
  rfl

theorem Window.localCell (h : Window s d m) (σ : Device) (i : Nat) :
    Well.result σ 28 (line s d) i=write s d i := by
  let z := line s d
  change cell σ.gate 28 (lag z 2 i) (lag z 1 i) (z i)=_
  cases i with
  | zero =>
    rw [write,if_neg (by omega)]
    simp only [cell,z,lag,line,Nat.not_succ_le_zero,if_false,Scan.read,
      decide_eq_true (Nat.zero_le _),Int.ofNat_zero,Int.zero_sub]
    have g := h.advance.west _ (Int.le_refl _)
    rw [g,h.west _ (Int.le_refl _),show -(↑(d+1:Nat):Int)= -↑d-1 by omega,alternative]
    rfl
  | succ i =>
    cases i with
    | zero =>
      rw [write,if_neg (by omega)]
      simp only [cell,z,lag,line,if_pos (by decide : 1≤1),if_neg (by decide : ¬2≤1),
        Scan.read,decide_eq_true (by omega : 1≤d+2),decide_eq_true (by omega : 1-1≤d+2)]
      rw [show (↑(1:Nat):Int)-↑(d+1:Nat)= -↑d by omega,step,
        show (↑(1-1:Nat):Int)-↑d= -↑d by omega,show (↑(1:Nat):Int)-↑d= -↑d+1 by omega,
        decide_eq_true (by omega : 0+1≤d+1+2),h.west (-↑d-1) (by omega),h.west (-↑d) (by omega),alternative]
      rfl
    | succ i =>
      rw [lag,lag,if_pos (by omega),if_pos (by omega),show i+1+1-2=i by omega,
        show i+1+1-1=i+1 by omega]
      simp only [cell,z,line,Scan.read,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_true_eq,decide_eq_false_iff_not]
      rw [if_neg (by omega),if_neg (by omega)]
      by_cases e : i+1+1=d+3
      · have k : (↑i:Int)-↑d=1 := by omega
        rw [k,show (↑(i+1:Nat):Int)-↑d=2 by omega,show (↑(i+1+1:Nat):Int)-↑d=3 by omega,
          write,line,show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)=2 by omega]
        simp [e,query,show i+1≤d+2 by omega]
        rfl
      rw [if_neg (by omega),write,if_neg (by omega),line,step,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)-1=↑i-↑d by omega,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)+1=↑(i+1+1:Nat)-↑d by omega,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)=↑(i+1:Nat)-↑d by omega]
      simp only [show i+1+1≤d+1+2 ↔ i+1≤d+2 by omega]

end Rule30.Watched.Control.Seven.Edge.Shore

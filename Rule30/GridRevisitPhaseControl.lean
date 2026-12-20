import Rule30.GridRevisitPhaseRegister

/-!
Complementary instructions after the last live read make the total
width and base cost independent of all data. Only the final gate can
add 34 ticks. No instruction tests the result during installation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fold
open HiddenFollow.Phase
open Tap (out delay)
open Bridge (Arrival)

def padding : List Bool → List Bool
  | [] => [false]
  | b::u => true::b::padding u

def extra : List Bool → Nat
  | [] => 0
  | b::u => step (!b)+extra u

def gate (f : Bool) := true::Bridge.head f
def suffix (f : Bool) (u : List Bool) := gate f++padding u
def program (f : Bool) (u : List Bool) := true::(code u++suffix f u)
def accepts (d f : Bool) (u : List Bool) := result d u || !f
def spanN (n : Nat) := 6930+4419*n
def deadline (n : Nat) := 6622+3314*n
def phase (n : Nat) := 94+52*n

theorem lengths (u : List Bool) :
    (code u).length=2*u.length ∧ (padding u).length=1+2*u.length ∧
    width u+distance (padding u)=837+4419*u.length ∧
    duration u+extra u=3314*u.length := by
  induction u with
  | nil => decide +kernel
  | cons b u ih =>
    unfold width at *
    simp only [code,padding,List.length_cons,distance,duration,extra]
    cases b <;> simp only [span,step,Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true] <;> omega

theorem shape (f : Bool) (u : List Bool) :
    distance (program f u)=spanN u.length ∧ (program f u).length=7+4*u.length := by
  obtain ⟨a,b,c,_⟩ := lengths u
  have w : distance (gate f)=4899 ∧ (gate f).length=5 := by cases f <;> decide
  rw [program,distance,show span true=1194 by rfl,distance_append,suffix,distance_append,
      w.1,List.length_cons,List.length_append,List.length_append,w.2]
  unfold width at c
  unfold spanN
  constructor <;> omega

theorem align (n : Nat) : (phase n+deadline n)%34=18 := by
  unfold phase deadline;omega

theorem padding_cost (s : State) (u : List Bool) (h : s≠.high) :
    finish s (padding u)=.low ∧
    elapsed s (padding u)+s.phase=651+extra u := by
  induction u generalizing s with
  | nil => cases s <;> first | decide | contradiction
  | cons b u ih =>
    have r := (by intro s;cases s <;> decide +kernel : ∀s b,s≠State.high →
      (s.next true).next b≠State.high ∧
      s.cost true+(s.next true).cost b+s.phase=step (!b)+((s.next true).next b).phase) s b h
    obtain ⟨e,t⟩ := ih _ r.1
    rw [padding,finish,finish,elapsed,elapsed,extra]
    exact ⟨e,by omega⟩

theorem suffix_cost (d f : Bool) (u : List Bool) :
    finish (out d) (suffix f u)=.low ∧
    delay d+elapsed (out d) (suffix f u)=4713+extra u+34*(!(d || !f)).toNat := by
  have z := (by decide +kernel : ∀d f, finish (out d) (gate f)=.low ∧
    delay d+elapsed (out d) (gate f)=4080+34*(!(d || !f)).toNat) d f
  obtain ⟨a,t⟩ := padding_cost .low u (by decide)
  rw [show State.low.phase=18 by rfl] at t
  rw [suffix,finish_append,elapsed_append,z.1,a]
  exact ⟨rfl,by omega⟩

theorem code_cost (d : Bool) (u : List Bool) :
    finish (out d) (code u)=out (result d u) ∧
    delay d+elapsed (out d) (code u)=duration u+delay (result d u) := by
  induction u generalizing d with
  | nil => cases d <;> decide
  | cons b u ih =>
    have z := (by decide +kernel : ∀d b, ((out d).next (!b)).next true=out (d || b) ∧
      delay d+(out d).cost (!b)+((out d).next (!b)).cost true=step b+delay (d || b)) d b
    have r := ih (d || b)
    rw [code,finish,finish,elapsed,elapsed,z.1,duration,
      show result d (b::u)=result (d || b) u by simp [result,Bool.or_assoc]]
    exact ⟨r.1,by omega⟩

theorem cost (d f : Bool) (u w : List Bool) :
    finish (out d) (code u++suffix f w)=.low ∧
    delay d+elapsed (out d) (code u++suffix f w)=
      duration u+4713+extra w+34*(!(accepts d f u)).toNat := by
  obtain ⟨a,t⟩ := code_cost d u
  obtain ⟨b,l⟩ := suffix_cost (result d u) f w
  rw [finish_append,elapsed_append,a,b,accepts]
  exact ⟨rfl,by omega⟩

theorem total (e f : Bool) (u : List Bool) :
    finish (Bridge.enter e) (program f u)=.low ∧
    1409+12*e.toNat+elapsed (Bridge.enter e) (program f u)=
      deadline u.length+34*(!(accepts (!e) f u)).toNat := by
  have z := (by decide +kernel : ∀ e, (Bridge.enter e).next true=out (!e) ∧
    1409+12*e.toNat+(Bridge.enter e).cost true=1909+delay (!e)) e
  have t := (lengths u).2.2.2
  obtain ⟨b,l⟩ := cost (!e) f u u
  rw [program,finish,elapsed,z.1,b,deadline]
  exact ⟨rfl,by omega⟩

end Rule30.Grid.Revisit.PhaseCounter.Fold

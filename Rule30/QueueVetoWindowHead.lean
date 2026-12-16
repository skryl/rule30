import Rule30.QueueVetoWindowClock

/-! The actual command's first raw data cell, even when its position
depends on the label, is crossed by the computed decision. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open Frontier (edge crown lead reach advance)

variable (w : Word) (k : Nat)

def pin := (baseClock w k).tap (index w.length+1)
def lag := Frontier.reach (pin w k)
def visit := release w.length k+lag w k

theorem west : pin w k<0 := by
  have g := strict w k (index w.length+1)
  change pin w k+↑(index w.length+1)<crown w.length at g
  rw [growth] at g
  unfold crown edge at g
  omega

theorem difference :
    Rightmost (impact w k (half w.length)) (signal w k) (pin w k) := by
  have v := (baseClock w k).front (cue w.length k) (index w.length+1)
  rw [Clock.row,Clock.row,show (baseClock w k).P=rate from rfl,
    show (baseClock w k).x=line w k from rfl,Nat.mul_add] at v
  exact v

private theorem bound {x y : Row} {a i : Int} (h : Rightmost x y a)
    (m : x i=true) (n : y i=false) : i≤a := by
  apply Int.le_of_not_gt
  intro g
  rw [h.2 i g,n] at m
  contradiction

theorem near : -2*↑(half w.length)≤pin w k := by
  let n := w.length
  let s := lead (parity w)
  have l : 0≤s := by unfold s lead;split <;> decide
  have p := enough n
  have d := duration n
  have r : cut n≤s-2*↑(half n) := by unfold cut;omega
  have a : signal w k (s-2*↑(half n))=false := by
    rw [raw _ _ _ r]
    exact (frontHigh w k).1 _ (by unfold s;omega)
  have b : impact w k (half n) (s-2*↑(half n))=true := by
    rw [travel _ _ _ _ r]
    exact (advance (frontHigh w k) (half n)).1.2
  have z : -2*(↑(half n) : Int)≤s-2*↑(half n) := by omega
  exact Int.le_trans z (bound (difference w k) b a)

theorem bounds :
    0<lag w k ∧ lag w k≤half w.length ∧ lag w k≤flight w.length ∧
    -2*↑(lag w k)≤pin w k ∧ pin w k≤ -2*↑(lag w k)+1 := by
  have := near w k
  have := west w k
  have := duration w.length
  unfold lag Frontier.reach
  omega

theorem neutral : signal w k (pin w k)=false := by
  rw [raw _ _ _ (by have := near w k;have := duration w.length;unfold cut;omega),
    pulse,if_pos (west w k)]

theorem head : frame (line w k) (tick w) (pin w k)=parity w := by
  let n := w.length
  obtain ⟨m,e⟩ := residue w k
  have z := (baseClock w k).stride (moment w) (index n+1) (2*m+(parity w).toNat)
  rw [Clock.row,Clock.row,show (baseClock w k).P=rate from rfl,Nat.mul_add,
      ←Nat.mul_assoc,←half,←tick,←e] at z
  change signal w k (pin w k)=(frame (line w k) (tick w) (pin w k) ^^ _) at z
  rw [neutral] at z
  cases h : parity w <;> cases j : frame (line w k) (tick w) (pin w k) <;>
    simp [h,j,Nat.add_mod,Nat.mul_mod] at z ⊢

theorem crossing : frame (line w k) (visit w k) (pin w k)=parity w := by
  obtain ⟨a,_,b,c,d⟩ := bounds w k
  exact levels w k _ a b _ c d

end Rule30.QueueVeto.Window

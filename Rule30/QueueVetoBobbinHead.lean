import Rule30.QueueVetoBobbinClock

/-! Locate the actual generated head inside the propagation
corridor, with no tap search in the physical initializer. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open Frontier (lead advance)

variable (w : Word) (k : Nat)

def pin := (baseClock w k).tap (index w.length+1)
def lag := Frontier.reach (pin w k)
def visit := release w.length k+lag w k

theorem west : pin w k<0 := by
  have g := strict w k (index w.length+1)
  change pin w k+↑(index w.length+1)<crown w.length at g
  rw [growth] at g
  unfold crown resolve Window.resolve width at g
  omega

theorem difference :
    Rightmost (impact w k (half w.length)) (signal w k) (pin w k) := by
  have g := Ruler.front ((baseClock w k).change (index w.length+1)) (release w.length k)
  rw [Clock.row,←Ruler.add,Nat.add_comm] at g
  exact g

theorem low (i : Int) (l : cutAt w.length≤i) (h : i<0) : signal w k i=false :=
  blank w k 0 i l (by omega)

private theorem bound {x y : Row} {a i : Int} (h : Rightmost x y a)
    (m : x i=true) (n : y i=false) : i≤a := by
  apply Int.le_of_not_gt
  intro g
  rw [h.2 i g,n] at m
  contradiction

theorem near : -2*↑(half w.length)≤pin w k := by
  let n := w.length
  let s := Frontier.lead (parity (labels w))
  have l : 0≤s := by unfold s Frontier.lead;split <;> decide
  have p := enough n
  have d := duration n
  have u : s≤2 := by unfold s Frontier.lead;split <;> decide
  have r : cutAt n≤s-2*↑(half n) := by rw [distance];omega
  have a : signal w k (s-2*↑(half n))=false := low w k _ r (by omega)
  have b : impact w k (half n) (s-2*↑(half n))=true := by
    rw [through w k _ _ (by omega),
      Window.travel _ _ _ _ (by rw [labelLength];exact r)]
    exact (advance (Window.frontHigh (labels w) _) (half n)).1.2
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

theorem neutral : signal w k (pin w k)=false :=
  low w k _ (by have := near w k;have := duration w.length;rw [distance];omega) (west w k)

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

end Rule30.QueueVeto.Bobbin

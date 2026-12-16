import Rule30.CouplerSurgeClock

/-! In laboratory coordinates successive columns one site farther
west receive a two-high signal one tick later. The natural train
can have any requested length without changing the installation. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}

def start (P u : Word) (j n : Nat) := (plate P).source+↑(tick P u j n)
def lag (P : Word) (j : Nat) := (plate P).distance (rank j)/2
def station (P u : Word) (j n : Nat) := start P u j n-↑(lag P j)
def rail (P u : Word) (j n : Nat) := run (base P u) (tick P u j n)
def Train (P u : Word) (j n r : Nat) :=
  ∀i,i≤r → Hit (rail P u j n) (station P u j n-↑i) (lag P j+i)

theorem move {x : Row} {t m : Nat} {s : Int} :
    Hit (Ruler.frame x t) s m ↔ Hit (run x t) (s+↑t) m := by
  have z (i : Nat) : run (Ruler.frame x t) i s=run (run x t) i (s+↑t) := by
    have v := congrFun (Ruler.add x t i) (s-↑i)
    rw [Ruler.frame,Ruler.frame,
      show s-↑i+↑(t+i:Nat)=s+↑t by omega,Int.sub_add_cancel] at v
    rw [←v,run_add]
  simp only [Hit,z]

theorem observation (f : Fires P u j b) (n : Nat) :
    Hit (rail P u j n) (station P u j n) (lag P j) ↔ b=false := by
  have e : station P u j n=Copper.site (plate P) (rank j)+↑(tick P u j n) := by
    unfold station start lag Copper.site;omega
  rw [e,rail,←move]
  cases b
  · exact iff_of_true (passes (plate P) (release f n) (Nat.le_refl _)) rfl
  have h := block f n
  exact iff_of_false (stopped (plate P) h.1 h.2) (by decide)

theorem long {n r : Nat} (h : (plate P).clear (rank j+2+2*r) (board P u j n)=true) :
    Train P u j n r := by
  obtain ⟨p,g⟩ := Copper.corridor _ _ _ h
  intro i l
  have y := length (plate P) (rank j) (2+2*r)
  rw [←Nat.add_assoc (rank j) 2 (2*r)] at y
  have z := front p g (lag P j+i) (by unfold lag;omega)
  rw [board,move] at z
  rw [show station P u j n-↑i=(plate P).source-↑(lag P j+i:Nat)+↑(tick P u j n) by
    unfold station start;omega]
  exact z

theorem anywhere (f : Fires P u j false) (r N : Nat) :
    ∃n,N<n ∧ Train P u j n r := by
  obtain ⟨m,_,g⟩ := aligned f 0
  let B := 2^(2*r)*(m+N+1)
  have l : m+N<B := Nat.lt_of_lt_of_le (by omega : m+N<m+N+1)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  refine ⟨B-m,by omega,long ?_⟩
  obtain ⟨q,y,k⟩ := aligned f (B-m)
  have h : 0<scale j := Nat.two_pow_pos _
  have t : m=q := Nat.eq_of_mul_eq_mul_left h (Nat.add_right_cancel (g.symm.trans k))
  rw [y,bias,if_neg (by decide),Nat.add_zero,←t,Nat.add_sub_of_le (by omega),Panel.reset]
  refine ⟨m+N+1,?_⟩
  unfold B
  rw [←Nat.mul_assoc,Nat.pow_add _ (rank j+2)]
  rfl

theorem fail (f : Fires P u j true) (n r : Nat) : ¬Train P u j n r := by
  intro h
  have e := h 0 (Nat.zero_le _)
  rw [Int.natCast_zero,Int.sub_zero,Nat.add_zero] at e
  exact Bool.false_ne_true ((observation f n).mp e).symm

end Rule30.Coupler.Surge

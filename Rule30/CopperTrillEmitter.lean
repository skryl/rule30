import Rule30.CopperTrillGate

/-! Each round has exactly one enabled slot. All other return groups are silent for every input. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

def board (u : Pins) (n : Nat) (e : Row) := Coda.start (script u n) e
def start (n k : Nat) := n+1+40*k+10*stage k
def signal (u : Pins) (r i : Nat) := decide (i<7+r) && score u (i+1)

variable (u : Pins) (n : Nat) (e : Row)

theorem stageBound (k : Nat) : stage k≤2 := by unfold stage;omega

theorem short {k i : Nat} (w : signal u (stage k) i=true) : i<9 := by
  have l := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp w).1
  have := stageBound k
  omega

set_option maxHeartbeats 1200000 in
theorem hotIff (k i : Nat) (h : i<40) :
    runAt (script u n) (n+1+40*k+i+1)=hot ↔
      i/10=stage k ∧ signal u (stage k) (i%10)=true := by
  by_cases w : i=39
  · subst i
    rw [show n+1+40*k+39+1=n+1+40*(k+1) by omega,entranceState]
    exact iff_of_false (by unfold turn;split <;> first | decide | split <;> decide)
      (fun g => by have := stageBound k;omega)
  have z : ∀a b c : Bool,∀d : Fin 3,∀r : Fin 39,
      let v := Pins.mk a b c
      atSlot v d.val (r.val+1)=hot ↔
        r.val/10=stage d.val ∧ signal v (stage d.val) (r.val%10)=true := by decide
  rw [Nat.add_assoc,block _ _ _ _ (entranceState _ _ _) (by omega),
    invariant u k (k%3) (by omega),show stage k=stage (k%3) by unfold stage;omega]
  exact z u.a u.b u.c ⟨k%3,by omega⟩ ⟨i,by omega⟩

theorem glow (j : Nat) :
    runAt (script u n) (j+1)=hot ↔ ∃k i,j=start n k+i ∧ signal u (stage k) i=true := by
  constructor
  · intro b
    have v : n+1≤j := by
      apply Nat.le_of_not_gt
      intro t
      rw [runAt,script,if_pos t] at b
      contradiction
    obtain ⟨g,i,l,rfl⟩ : ∃g i : Nat,i<40 ∧ j=n+1+40*g+i :=
      ⟨(j-(n+1))/40,(j-(n+1))%40,by omega,by omega⟩
    obtain ⟨p,w⟩ := (hotIff _ _ _ _ l).mp b
    exact ⟨g,i%10,by unfold start;omega,w⟩
  rintro ⟨k,i,rfl,b⟩
  have l := short _ b
  have := stageBound k
  rw [start,Nat.add_assoc _ (10*stage k) i,hotIff _ _ _ _ (by omega),
    show (10*stage k+i)%10=i by omega]
  exact ⟨by omega,b⟩

theorem lamp (t : Nat) : MovingReel.watch (board u n e) t ↔
    ∃k i,t=moment (start n k+i) ∧ signal u (stage k) i=true := by
  rw [board,Coda.lampAt]
  constructor
  · rintro ⟨j,rfl,v⟩
    obtain ⟨k,i,rfl,b⟩ := (glow u n j).mp v
    exact ⟨k,i,rfl,b⟩
  rintro ⟨k,i,rfl,b⟩
  exact ⟨_,rfl,(glow u n _).mpr ⟨k,i,rfl,b⟩⟩

theorem localAt (k i : Nat) (h : i<20) :
    MovingReel.watch (board u n e) (moment (start n k+i)) ↔ signal u (stage k) i=true := by
  rw [lamp]
  constructor
  · rintro ⟨g,j,t,a⟩
    have l := short _ a
    have := stageBound g
    have := stageBound k
    unfold moment period start at t
    have v : k=g := by omega
    subst g
    rw [show i=j by omega]
    exact a
  exact fun a => ⟨k,i,rfl,a⟩

end Rule30.Copper.Trill

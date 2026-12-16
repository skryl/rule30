import Rule30.PentaTollSwiftRepeatPort
import Rule30.PentaTollSwiftWatch

/-! A spatial Toll detector sees the same result throughout the
current slot if the admission site is assigned 344 ticks from its
end. At every starting tick the detector lies strictly outside
the assignment's forward cone until the next slot. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
open Holly.Home (period)
open Chart (Pair)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def pairs (x : Row) (p : Program) (j : Nat) (a : Pair) : Nat → Pair
  | 0 => a
  | k+1 => ((p (j+k)).next (pairs x p j a k),(p (j+k)).admit && new (run x (length*k)))

def addr (x : Row) (p : Program) (j : Nat) (a : Pair) (k : Nat) :=
  if k%2=0 then (p (j+k/2)).act.second.addr (pairs x p j a (k/2))
  else (p (j+k/2)).dest (pairs x p j a (k/2))

def hit (c : Rule) (a : Pair) := c.act==.stop && a.2 && !a.1

variable {x : Row} {p : Program} {j : Nat} {a : Pair}

theorem live (h : Ready x p j a) (k : Nat) :
    Ready (run x (length*k)) p (j+k) (pairs x p j a k) := by
  induction k with
  | zero => rw [Nat.mul_zero,run,Nat.add_zero,pairs];exact h
  | succ k ih =>
    have z := Rule.effect (p:=pairs x p j a k) (c:=p (j+k))
      (y:=supply p (j+k+1)) ih.installed
    rw [Nat.mul_succ,run_add,show j+(k+1)=j+k+1 by omega,pairs]
    exact z.restored

theorem watch (h : Ready x p j a) : Eye.Watch x (addr x p j a) := by
  constructor
  intro k
  obtain ⟨i,rfl|rfl⟩ := halves k
  · have z := Rule.effect (p:=pairs x p j a i) (c:=p (j+i))
      (y:=supply p (j+i+1)) (live h i).installed
    rw [addr,if_pos (by omega),show 2*i/2=i by omega,depart,
      show period*(2*i)=length*i by unfold period length;omega,run_add]
    exact ⟨_,z.launch⟩
  have z := Rule.effect (p:=pairs x p j a i) (c:=p (j+i))
    (y:=supply p (j+i+1)) (live h i).installed
  rw [addr,if_neg (by omega),show (2*i+1)/2=i by omega,depart,
    show period*(2*i+1)=length*i+period by unfold period length;omega,run_add,run_add]
  exact ⟨_,z.landing⟩

theorem plain (h : Ready x p j a) (t : Nat) (l : t<length) :
    plate.fires (run x t) ↔ t=11235 ∧ hit (p j) a=true := by
  rw [(watch h).spatial]
  constructor
  · rintro ⟨k,rfl,b⟩
    have g : k=0 ∨ k=1 := by unfold length anchor period at l;omega
    rcases g with rfl|rfl
    · exact ⟨rfl,((p j).act.mark a).mp b⟩
    change (p j).dest a=2 at b
    rw [Rule.dest] at b
    split at b
    · exact False.elim ((show ∀q,Eye.launchState q≠2 by decide) _ b)
    exact False.elim ((show ∀q,Eye.state q false≠2 by decide) _ b)
  rintro ⟨rfl,b⟩
  exact ⟨0,rfl,((p j).act.mark a).mpr b⟩

theorem outside (x : Row) (b : Bool) (t : Nat) (i : Int) (l : i+t<220) :
    run (put x 220 b) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,put,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def slot (x : Row) (c : Rule) (b : Bool) (t : Nat) :=
  if c.admit=true ∧ 138730≤t then run (write x b) (t-138730) else run x t

theorem safe (x : Row) (c : Rule) (b : Bool) (t : Nat) (l : t<length)
    (i : Int) (hi : i< -124) : slot x c b t i=run x t i := by
  rw [slot]
  split
  · rename_i z
    rw [write,outside _ _ _ _ (by unfold length at l;omega),←run_add,Nat.add_sub_of_le z.2]
  rfl

theorem spatial (h : Ready x p j a) (b : Bool) (t : Nat) (l : t<length) :
    plate.fires (slot x (p j) b t) ↔ t=11235 ∧ hit (p j) a=true := by
  refine Iff.trans ?_ (plain h t l)
  have z (y : Row) : plate.fires y ↔
      ∀i : Int, -18139≤i → i<308 → y (-4740+(-790+i))=Holly.Home.signal i := by
    have e := shifted y 0
    rw [run,run,Holly.Home.fires] at e
    exact e
  rw [z,z]
  exact forall_congr' (fun i => forall_congr' (fun _ => forall_congr' (fun hi => by
    rw [safe x _ _ t l _ (by omega)])))

end Rule30.Penta.Toll.Swift.Port

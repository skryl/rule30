import Rule30.PentaTollSwiftBootFixed

/-! For the variable-delay pipe, start immediately with the
initial word. There is one period per symbol. The entire first
sweep still uses protected loads, followed by the same west. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def n (w : List Token) := Nine.fixed.period*w.length
def groups (w : List Token) := Nine.fixed.period/3*w.length
def menu (w : List Token) : Menu := fun g =>
  if g<groups w then some (Nine.fixed.startBit w (g+groups w)) else echo g
def board (w : List Token) := row cards (menu w)
def trial (w : List Token) : Row := fun i =>
  if i < -↑(length*n w:Nat) then false
  else if i<0 then build cards (menu w) 0 (n w) i else board w i
def patch (w : List Token) :=
  List.ofFn (fun i : Fin (8+length*n w) => run (trial w) (length*n w) i.val)
def armed (w : List Token) := setup.row (patch w)

theorem align (w : List Token) : n w=3*groups w := by
  rw [n,groups,←Nat.mul_assoc,show 3*(Nine.fixed.period/3)=Nine.fixed.period by
    have := Nine.fixed.aligned
    omega]

theorem loaded (w : List Token) : Fits (board w) cards (menu w) := seed _ _

theorem common (w : List Token) (i : Int) (l : i<0) : run (board w) (length*n w) i=wall i := by
  have t : supply cards (menu w) (n w)=supply cards echo 0 := by
    have d := align w
    apply sameSupply (by omega)
    · intro j
      have a (k : Nat) : cards (j+Nine.fixed.period*k)=cards j := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic.2.2,ih]
      rw [n,Nat.add_comm _ j,Nat.zero_add,a]
    intro j
    rw [show (n w+j)/3=j/3+groups w by omega,menu,if_neg (by omega),groups,repeats,Nat.zero_add]
  have a := ((loaded w).live (n w)).base i l
  rw [wall,row,if_pos l,←t]
  exact a

theorem agree (w : List Token) (i : Int) (l : -↑(length*n w:Nat)≤i) : trial w i=board w i := by
  rw [trial,if_neg (by omega)]
  split
  · rename_i a
    rw [board,row,if_pos a]
    exact (pins cards (menu w) 0 (n w) i l a).symm
  rfl

theorem restart (w : List Token) : armed w=run (board w) (length*n w) := by
  funext i
  rw [armed,setup]
  by_cases a : i<0
  · rw [Eye.appendInput_left _ _ _ _ (by rw [edge];exact a),wallBuilt,outside,if_pos a,common w i a]
  have g := Eye.appendInput_right base Preload.zeros (patch w) i.toNat
  rw [edge,show (0:Int)+↑i.toNat=i by omega] at g
  rw [g]
  split
  · simp only [patch,List.getElem_ofFn,show (↑i.toNat:Int)=i by omega]
    exact cone (agree w) _ _ (by omega)
  rename_i h
  rw [patch,List.length_ofFn] at h
  have b : ∀j : Int,8≤j → board w j=false := by
    intro j l
    rw [board,row,if_neg (by omega),if_neg (by omega)]
  rw [beyond b _ _ (by omega)]
  simp [Period.read,Preload.zeros]

theorem shrunk (w : List Token) :
    (patch w).length=8+length*(Nine.fixed.period*w.length) ∧
    (Boot.patch w).length=8+ticks+9*((patch w).length-8) := by
  rw [patch,List.length_ofFn,size,ticks,n]
  unfold length
  omega

theorem initial (w : List Token) (x : Row) {j : Nat} (h : j<n w) :
    receive cards (menu w) x j=Nine.fixed.seedBit w (j+n w) := by
  have a := align w
  have g : Nine.fixed.openAt (j+n w)=Nine.fixed.openAt j := Nine.fixed.openPeriod j w.length
  change (Nine.fixed.openAt j && wire (menu w) x j)=_
  rw [wire,menu,if_pos (by omega),←g]
  cases f : Nine.fixed.openAt (j+n w) with
  | true =>
    rw [←Nine.fixed.startAt _ _ f,show (j+n w)/3=j/3+groups w by omega]
    rfl
  | false =>
    rw [Bool.false_and]
    symm
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨i,l,e⟩ := (Nine.fixed.seedBit_iff _ _).mp b
    rw [e,Nine.fixed.openRoot] at f
    contradiction

theorem root (w : List Token) (x : Row) (i : Nat) (l : i<w.length) (t : Nat) (u : t<Nine.fixed.period) :
    receive cards (menu w) x (Nine.fixed.period*i+t)=true ↔ t=Nine.fixed.root w[i] := by
  have b := Nat.mul_le_mul_left Nine.fixed.period l
  rw [Nat.mul_succ] at b
  rw [initial _ _ (by unfold n;omega),n,show Nine.fixed.period*i+t+Nine.fixed.period*w.length=
    t+Nine.fixed.period*(w.length+i) by rw [Nat.mul_add];omega,Nine.Code.seedBit,
    Nat.add_mul_div_left _ _ Nine.fixed.pos,Nat.div_eq_of_lt u,Nat.zero_add,Nat.add_sub_cancel_left,
    if_pos (by omega),dif_pos l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,decide_eq_true_eq]

end Rule30.Penta.Toll.Swift.Hold.Boot.Short

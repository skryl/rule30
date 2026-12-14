import Rule30.QuickDecadeRun
import Rule30.FiniteDriver

/-!
A motion changes the origin of coordinates only. The boundary programs
are ordinary initial cells. A prefix of d prescribed ticks fixes the
first d sites of the inverse rail independently of every later command.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail Schedule packed rewind pairs pull)
open FiniteDriver (Machine)

def here (z : Row) (i : Int) : Row := fun j => z (i+j)

theorem translated (z : Row) (i : Int) (t : Nat) :
    run (here z i) t=here (run z t) i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext j
    simp only [here,step,show i+(j-1)=i+j-1 by omega,show i+(j+1)=i+j+1 by omega]

theorem twice (z : Row) (i j : Int) : here (here z i) j=here z (i+j) := by
  funext x
  simp only [here,Int.add_assoc]

def insert : Machine := Machine.delay (fun j => (95:Nat).testBit (6-j)) 7

def grow (x : Nat) := 95+128*x

theorem shift (r : Rail) (x : Nat) :
    here (packed (insert.run r) x) (-7) = packed r (grow x) := by
  funext i
  rw [here]
  by_cases l : i≤0
  · rw [packed,if_pos (by omega),insert,Machine.delay_ok,if_neg (by omega),
      packed,if_pos l,show (-(-7+i)).toNat-7=(-i).toNat by omega]
  by_cases h : i≤7
  · have m : grow x%2^7=95 := by unfold grow;omega
    have e := congrArg (fun x : Nat => x.testBit (i-1).toNat) m
    simp only [Nat.testBit_mod_two_pow,show decide ((i-1).toNat<7)=true by
      exact decide_eq_true (by omega),Bool.true_and] at e
    rw [packed,if_pos (by omega),insert,Machine.delay_ok,if_pos (by omega),
      packed,if_neg l,show 6-(-(-7+i)).toNat=(i-1).toNat by omega]
    exact e.symm
  have m : grow x >>> 7=x := by rw [Nat.shiftRight_eq_div_pow];unfold grow;omega
  rw [packed,if_neg (by omega),packed,if_neg l]
  exact (show (grow x >>> 7).testBit (-7+i-1).toNat=x.testBit (-7+i-1).toNat by rw [m]).symm.trans
    (by rw [Nat.testBit_shiftRight,show 7+(-7+i-1).toNat=(i-1).toNat by omega])

theorem pull_agree {r s : Rail} (p : Decade.Pair) (i : Nat)
    (e : ∀ j, j<i → r j=s j) : pull r p i=pull s p i := by
  have h : pairs r p i=pairs s p i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,pairs,e i (by omega),ih (fun j l => e _ (by omega))]
  exact congrArg Prod.fst h

theorem local_rail (r s : Rail) (f : Schedule) (t d i : Nat) (l : i<d) :
    rewind r f t d i=rewind s f t d i := by
  induction d generalizing t i with
  | zero => omega
  | succ d ih =>
    rw [rewind,rewind]
    exact pull_agree _ _ (fun j _ => ih _ _ (by omega))

def beat (t : Nat) : Decade.Pair := (decide (t%4≠0),false)
def west (t j : Nat) := Watched.wall t (-↑j)
private def edge (t j : Nat) : Decade.Pair := (west t j,west t (j-1))

private theorem ground (t : Nat) : pull (west (t+1)) (beat t)=west t := by
  have init : (beat t).1=west t 0 ∧
      pairs (west (t+1)) (beat t) 1=edge t 1 := by
    have u : ∀ t : Fin 4, (beat t.val).1=west t.val 0 ∧
        pairs (west (t.val+1)) (beat t.val) 1=edge t.val 1 := by decide +kernel
    simpa only [beat,west,pairs,edge,Watched.wall,Nat.mod_mod,
      show (t%4+1)%4=(t+1)%4 by omega] using u ⟨t%4,by omega⟩
  have advance (i : Nat) :
      Decade.push (west (t+1) (i+1)) (edge t (i+1))=edge t (i+2) := by
    have a : ∀ t : Fin 4, ∀ i : Fin 7,
        Decade.push (west (t.val+1) (i.val+1)) (edge t.val (i.val+1))=
        edge t.val (i.val+2) := by decide +kernel
    have e (k : Nat) : (-↑(i%7+k : Nat) : Int)%7=-↑(i+k : Nat)%7 := by omega
    simpa only [edge,Nat.add_sub_cancel,show ∀ n : Nat, n+2-1=n+1 from fun n => rfl,
      west,Watched.wall,Nat.mod_mod,show (t%4+1)%4=(t+1)%4 by omega,e,
      show (-↑(i%7) : Int)%7=-↑i%7 by omega] using a ⟨t%4,by omega⟩ ⟨i%7,by omega⟩
  have y (i : Nat) : pairs (west (t+1)) (beat t) (i+1)=edge t (i+1) := by
    induction i with
    | zero => exact init.2
    | succ i ih => rw [pairs,ih];exact advance _
  funext i
  cases i with
  | zero => exact init.1
  | succ i => exact congrArg Prod.fst (y i)

theorem planted (r : Rail) (t d i : Nat) (l : i<d) :
    rewind r beat t d i=west t i := by
  have usual (t d : Nat) : rewind (west (t+d)) beat t d=west t := by
    induction d generalizing t with
    | zero => rfl
    | succ d ih =>
      rw [rewind,show t+(d+1)=t+1+d by omega,ih,ground]
  rw [local_rail r (west (t+d)) beat t d _ l,usual]

end Rule30.Quick.Seven.Library.Carrier

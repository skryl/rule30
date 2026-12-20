import Rule30.GridRevisitPhaseDelayRateLookup

/-!
Two ticks into the installation each request occupies one literal
cell. Replacing it alone selects a prefix length without changing
either the independent weights or the western literal/opcode table.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
open HiddenTile HiddenFollow HiddenFollow.Phase
open Relay (put play)
open Pair (Bits Initial replace)
open Unary (Program)
open Dynamic (space)
open Scan (Mark)

def board (f g w : Bits) (v : Program) := run (row f g w v) 2
def base (k : Nat) : Int := 16187+90958*↑k
def pin (k : Nat) : Int := base k+183
def request (w : Bits) (k : Nat) := time (address w k)-2

variable {f g w : Bits} {k : Nat}

theorem cells (f g w : Bits) (v : Program) (k : Nat) :
    Strip (row f g w v) (base k) 390 (Pair.cell (f k) (g k)) := by
  have h := (stored f g w v).cell (73*k)
  rwa [space,space,if_pos (by omega),if_pos (by omega),show 73*k/73=k by omega,
    show root 16187 (73*k)=base k by unfold root base;omega] at h

theorem local_pair (f g w : Bits) (v : Program) (k i : Nat) (l : i<6) :
    board f g w v (base k+178+↑i)=if i=5 then f k
      else (play (Pair.cell false (g k)) 2).testBit (176+i) := by
  have h := Relay.evolve (cells f g w v k) 2 (176+i) (by omega)
  rw [Ruler.frame,show base k+↑(176+i:Nat)+↑(2:Nat)=base k+178+↑i by omega,
    Pair.local_check _ _ ⟨i,l⟩] at h
  exact h

theorem raw (f g w : Bits) (v : Program) (k : Nat) : board f g w v (pin k)=f k := by
  rw [pin,show base k+183=base k+178+↑(5:Nat) by omega,
    local_pair _ _ _ _ _ _ (by decide),if_pos rfl]

set_option exponentiation.threshold 1300 in
theorem apart (f g w : Bits) (v : Program) (k : Nat) (d : Bool) (p : Int)
    (l : p≠base k+180) (u : p≠base k+181) :
    row (replace f k d) g w v p=row f g w v p := by
  by_cases e : p<16187
  · rw [westward _ _ _ _ _ e,westward _ _ _ _ _ e,Dynamic.row,Dynamic.row,
      Pair.Converter.install,Pair.Converter.install]
    split
    · rfl
    have z : p<15423+764 := by omega
    rw [if_pos z,if_pos z]
  rw [row,row,tape,tape,if_neg e,if_neg e]
  dsimp only
  rw [Dynamic.updated,replace]
  split
  · rename_i y
    have a : ∀b c,Pair.cell b c<2^390 := by decide +kernel
    rw [slot,slot,Nat.testBit_two_pow_mul_add _ (a _ _),Nat.testBit_two_pow_mul_add _ (a _ _)]
    split
    · rw [Pair.separate,Pair.separate (space f _),Pair.mask _ (by unfold base at l;omega)
        (by unfold base at u;omega)]
      simp
    rfl
  rfl

theorem edit (f g w : Bits) (v : Program) (k : Nat) (d : Bool) :
    put (board f g w v) (pin k) d=board (replace f k d) g w v := by
  funext i
  rw [put]
  by_cases e : i=pin k
  · rw [if_pos e,e,raw,replace,if_pos rfl]
  rw [if_neg e]
  unfold pin at e
  by_cases a : base k+178≤i ∧ i<base k+183
  · let r := (i-(base k+178)).toNat
    have l : r<6 := by unfold r;omega
    rw [show i=base k+178+↑r by unfold r;omega,local_pair _ _ _ _ k r l,
      local_pair _ _ _ _ k r l,if_neg (by unfold r;omega),if_neg (by unfold r;omega)]
  symm
  apply light_cone
  exact fun j h r => apart _ _ _ _ _ _ _ (by omega) (by omega)

theorem reply (h : Initial f g k) (w d : Bits) (u : Program) :
    let x := board f g w (Jump.table d u)
    let j := address w k
    let t := request w k
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d j) ∧
    run x t (-175)=d j ∧ run x (t+3742) (-1416)=(u j).apply (d j) ∧
    ∀c,run (put (run x t) (-175) c) 3742 (-1416)=(u j).apply c := by
  have e : 2+request w k=time (address w k) := by unfold request time;omega
  obtain ⟨a,b,c,z⟩ := lookup h w d u
  dsimp only [board]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i l r
    rw [←run_add]
    exact a _ (by omega) r
  · rwa [←run_add,e]
  · rw [←run_add,e]
    exact (c 0).1
  · rw [←run_add,←Nat.add_assoc,e]
    exact (c 0).2
  rwa [←run_add,e]

theorem decision (f g w : Bits) (v : Program) :
    Query.Signal (board f g w v) ↔ ∃k,(f k && g k)=true := by
  constructor
  · rintro ⟨t,d,h⟩
    rw [board,←run_add] at h
    apply Classical.byContradiction
    intro e
    exact (quiet (fun i => Bool.eq_false_iff.mpr (fun l => e ⟨i,l⟩)) w v).never (2+t) d h
  rintro ⟨k,h⟩
  obtain ⟨i,r⟩ := Pair.least h
  have y := (active r w v).marked
  refine ⟨request w i,Unary.eval v true (2*address w i),?_⟩
  rw [board,←run_add,request,Nat.add_sub_of_le (by unfold time;omega)]
  exact (y.2 _).mpr rfl

theorem tails (f g w d : Bits) (u : Program) (m n : Nat)
    (e : ∀j,m≤j → f j=false ∧ g j=false ∧ w j=false) (a : Jump.bank d u n) :
    let x := row f g w (Jump.table d u)
    (∀i,base m≤i → x i=(slot false false false).testBit ((i-16187)%1246).toNat) ∧
    (∀i : Int,i< -1194-9966*(n:Int) →
      x i=Jump.install (fun _ => false) (Jump.table (fun _ => false) (fun _ => .hold)) i) := by
  constructor
  · intro i l
    have z := e ((i-16187).toNat/1246/73) (by unfold base at l;omega)
    rw [row,tape,if_neg (by unfold base at l;omega)]
    dsimp only
    rw [space,space,spread,z.1,z.2.1,z.2.2,ite_self]
  intro i l
  have d0 : n≤index i/2 := by unfold index;omega
  rw [westward _ _ _ _ _ (by omega),Dynamic.below _ _ _ _ (by omega),
    Jump.install,Jump.install,if_pos (by omega),if_pos (by omega),Jump.table,Jump.table,
    (a _ d0).2,(a _ (by omega : n≤index i/2+1)).1]

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate

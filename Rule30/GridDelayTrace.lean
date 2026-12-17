import Rule30.GridDelayStore

/-!
Locate actual Rule 30 cells carrying the parity after each raw bit,
and the first pulse arrival at any cut in the retention region.
All observations are consequences of the initial row.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def blocks (w : Script) := program (Scale.expand w)
def spanOf (w : Script) := 104895*trials w+1242*Scale.flips w
def phaseOf (w : Script) := 2457*trials w+32*Scale.flips w
def tickOf (w : Script) :=
  80163*trials w+954*Scale.flips w+918*score w false+wait (value w false)

def Signal (x : Row) (r : Int) (p t : Nat) (s : Bool) :=
  (∀ a<t, frame x a r=(pair (17+p+a)).testBit 0) ∧
  (pair (17+p+t)).testBit 0=true ∧
  frame x t r=false ∧ frame x t (r+1)=(!s)

theorem block_lengths (w : Script) :
    width (blocks w)=spanOf w ∧ offset (blocks w)=phaseOf w :=
  (Scale.dimensions w).2

theorem value_expanded (w : Script) (s : Bool) : value (Scale.expand w) s=value w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => rw [Scale.expand,value,value,ih]
    | some a =>
      rw [Scale.expand,value_add,show value (List.replicate 27 (some a)) s=s from
        (sample a s 27).1,ih,value,update]

theorem time_expanded (w : Script) : duration (blocks w) false=tickOf w := by
  rw [blocks,(Weave.read ..).2,value_expanded,Scale.tally,(Scale.dimensions w).1,tickOf]
  omega

theorem split (w z : Script) (k : Nat) :
    Scale.wire (w++z) k=blocks w++Scale.wire z k := by
  have e : Scale.expand (w++z)=Scale.expand w++Scale.expand z := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp only [List.cons_append,Scale.expand,ih,List.append_assoc]
  simp only [Scale.wire,Scale.line,closed,blocks,e,program,List.flatMap_append,
    List.append_assoc]

theorem prefix_cold {x : Row} {j : Int} {p : Nat} {as bs : List Block}
    (h : Cold x j p (as++bs)) : Cold x j p as := by
  induction as generalizing j p with
  | nil => trivial
  | cons a as ih =>
    rw [List.cons_append,Cold] at h
    exact ⟨h.1,ih h.2⟩

theorem trace {w z v : Script} {k : Nat} (h : w=z++v) :
    Signal (Balance.board (fun _ => false) w k) (Scale.start w-↑(spanOf z))
      (phaseOf z) (tickOf z) (value z false) := by
  have a := (Balance.ready (fun _ => false) w k).1
  have b : Balance.board (fun _ => false) w k (Scale.start w+957)=false :=
    Balance.above _ _ _ (Int.le_refl _)
  rw [show Scale.wire w k=blocks z++Scale.wire v k by rw [h,split]] at a
  have c : Loaded (Balance.board (fun _ => false) w k) (Scale.start w) (blocks z) :=
    ⟨prefix_cold a.1,a.2⟩
  obtain ⟨d,e,f⟩ := c.first b
  have q := c.arrive b 1 (by decide)
  have bit (s : Bool) : (tip s).testBit 1=(!s) := by cases s <;> decide
  rw [←(block_lengths z).1,←(block_lengths z).2,←time_expanded,←value_expanded,
    ←(Weave.read ..).1]
  exact ⟨d,f,e,q.trans (bit _)⟩

def emit (a : Bool) : Nat → Word → Script
  | _, [] => []
  | m, b::x => lead b++tests a m++emit a (2*m) x

def running : Bool → Word → Bool
  | s, [] => s
  | s, b::x => running (carry s b) x

theorem written (a : Bool) (m : Nat) (x y : Word) :
    ∃ z, write a m (x++y)=emit a m x++z := by
  induction x generalizing m with
  | nil => exact ⟨_,rfl⟩
  | cons b x ih =>
    obtain ⟨z,h⟩ := ih (2*m)
    exact ⟨z++close b,by simp only [List.cons_append,write,emit,h,List.append_assoc]⟩

theorem emitted (a s : Bool) (m : Nat) (x : Word) :
    value (emit a m x) s=running s x := by
  induction x generalizing s m with
  | nil => rfl
  | cons b x ih =>
    rw [emit,value_add,value_add,first,(sample ..).1,ih,running]

theorem generated (x y : Word) (g : Nat) (es : List Edit) (u : Word) :
    let w := script (x++y) g es u
    let z := emit true 1 x
    Signal (install (x++y) g es u) (Scale.start w-↑(spanOf z))
      (phaseOf z) (tickOf z) (running false x) := by
  dsimp only
  obtain ⟨v,h⟩ := written true 1 x y
  rw [←emitted true false 1]
  apply trace (v:=v++after (x++y).length g es u)
  rw [script,h,List.append_assoc]

def size (n : Nat) := 104895*limit n+2484*n
def phase0 (n : Nat) := 2457*limit n+64*n
def baseTime (n : Nat) := 80163*limit n+1908*n+699
def entered (x : Word) := baseTime x.length+918*number x
def cutoff (x : Word) (g : Nat) (es : List Edit) (u : Word) :=
  Scale.start (script x g es u)-↑(size x.length)

theorem split_tests (b : Bool) (m n : Nat) :
    tests b (m+n)=tests b m++tests b n := by
  induction m with
  | zero => simp [tests]
  | succ m ih =>
    rw [Nat.succ_add,show tests b (m+n+1)=some b::tests b (m+n) from List.replicate_succ,
      show tests b (m+1)=some b::tests b m from List.replicate_succ,ih,List.cons_append]

theorem passage (x : Word) (g : Nat) (es : List Edit) (u : Word) (i : Nat)
    (hi : i≤guard x.length g) :
    Signal (install x g es u) (cutoff x g es u-104895*↑i)
      (phase0 x.length+2457*i) (entered x+80163*i) false := by
  let v := tests true (guard x.length g-i) ++ modify es ++ ask 1 u
  let z := write true 1 x ++ tests true i
  have h : script x g es u=z++v := by
    rw [script,after,show tests true (guard x.length g)=tests true i++
      tests true (guard x.length g-i) by rw [←split_tests,Nat.add_sub_of_le hi]]
    simp only [z,v,List.append_assoc]
  have q := trace (k:=bound es u) h
  obtain ⟨a,b,c,d⟩ := sample true false i
  obtain ⟨l,r⟩ := geometry true 1 x
  have f : value z false=false := by unfold z; rw [value_add,restore,a]
  have e : tickOf z=entered x+80163*i := by
    rw [tickOf,f]
    simp only [z,trials_add,flips_add,l,r,c,d,Balance.add,tally,if_true,Nat.one_mul,
      restore,b,show points (some true) false=0 from rfl,Nat.mul_zero,entered,baseTime,number,
      show wait false=699 from rfl]
    omega
  have s : spanOf z=size x.length+104895*i ∧ phaseOf z=phase0 x.length+2457*i := by
    simp only [spanOf,phaseOf,z,trials_add,flips_add,c,d,l,r,Nat.one_mul,size,phase0]
    exact ⟨by omega,by omega⟩
  rw [s.1,s.2,e,f] at q
  rw [cutoff,show Scale.start (script x g es u)-↑(size x.length)-104895*↑i=
    Scale.start (script x g es u)-↑(size x.length+104895*i) by omega]
  exact q

end Rule30.Grid.DelayWord

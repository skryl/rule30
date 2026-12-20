import Rule30.GridRevisitPhaseDelayLookup

/-!
A literal in the indirect table is a single raw input bit. Four
fixed cells of the next plate identify its operation. Neither
input position depends on the address calculation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Jump
open HiddenFollow.Phase
open HiddenTile (Strip)
open Unary (Program Op)
open Seek (Bits)

def code (a : Op) (n : Nat) := (Unary.body a (31+32*n) >>> 1059)%16
def start (n : Nat) : Int := -4983-4983*↑n
def offsetBit (n : Nat) :=
  ([551,547,542,540,532,539,536,539,534,541,539,537,544,544,545,543,544][n%17]?).getD 0
def dataSite (k : Nat) := start (2*k-1)+↑(offsetBit (2*k-1))
def opSite (k : Nat) := start (2*k)+1059

set_option maxRecDepth 6000
set_option exponentiation.threshold 3900
set_option maxHeartbeats 20000000

theorem distinct (a b : Op) : ∀n : Fin 17, code a n.val=code b n.val → a=b := by
  cases a <;> cases b <;> decide +kernel

theorem repeats (a : Op) (n : Nat) : code a n=code a (n%17) := by
  rw [code,code,Unary.body,Unary.body,show (31+32*n)%34=(31+32*(n%17))%34 by omega]

theorem raw (d : Bool) (n : Nat) : offsetBit n<3789 ∧
    (Unary.body (literal d) (31+32*n)).testBit (offsetBit n)=d := by
  have h : ∀d,∀i : Fin 17,offsetBit i.val<3789 ∧
      (Unary.body (literal d) (31+32*i.val)).testBit (offsetBit i.val)=d := by
    decide +kernel
  have e := h d ⟨n%17,by omega⟩
  simp only [offsetBit,Unary.body,Nat.mod_mod,
    show (31+32*(n%17))%34=(31+32*n)%34 by omega] at e ⊢
  exact e

theorem pins (x : Row) (v : Program) (n : Nat) :
    Strip (install x v) (start n+1059) 4 (code (v n) n) := by
  intro i l
  have e := ((ahead x v).2 n).1 (1059+i) (by omega)
  rw [show (0:Int)-1194-4983*↑n-3789+↑(1059+i:Nat)=start n+1059+↑i by unfold start;omega] at e
  rw [e,code,show 16=2^4 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,
    Bool.true_and,Nat.testBit_shiftRight]

theorem decode (x : Row) (v : Program) (n : Nat) (q : Op) :
    Strip (install x v) (start n+1059) 4 (code q n) ↔ q=v n := by
  constructor
  · intro h
    apply distinct _ _ ⟨n%17,by omega⟩
    dsimp only
    rw [←repeats q n,←repeats]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<4
    · rw [←h i l,←pins x v n i l]
    rw [code,code,show 16=2^4 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    simp [l]
  intro h
  rw [h]
  exact pins x v n

theorem inputs (a b f z d : Bits) (u : Program) (k : Nat) (l : 0<k) :
    let x := machine a b f z (table d u)
    x (dataSite k)=d k ∧ ∀q,Strip x (opSite k) 4 (code q (2*k)) ↔ q=u k := by
  constructor
  · obtain ⟨g,r⟩ := raw (d k) (2*k-1)
    have e := ((ahead (Query.board a b f z) (table d u)).2 (2*k-1)).1 _ g
    rw [select_data _ _ _ l,show (0:Int)-1194-4983*↑(2*k-1:Nat)-3789+
      ↑(offsetBit (2*k-1))=dataSite k by unfold dataSite start;omega] at e
    exact e.trans r
  intro q
  rw [machine,opSite,decode,select_op]

def bank (d : Bits) (u : Program) (n : Nat) :=
  ∀i,n≤i → d i=false ∧ u i=.hold

theorem tails (a b f z d : Bits) (u : Program) (m n : Nat)
    (e : ∀j,m≤j → a j=false ∧ b j=false ∧ f j=false) (p : bank d u n) :
    let x := machine a b f z (table d u)
    (∀i,Query.home m≤i → x i=Query.slot false false false ((i-24126)%485418)) ∧
    (∀i : Int,i< -1194-9966*(n:Int) →
      x i=install (fun _ => false) (table (fun _ => false) (fun _ => .hold)) i) := by
  constructor
  · intro i l
    rw [machine,east _ _ _ (by unfold Query.home at l;omega)]
    exact Query.right z e l
  intro i l
  have d0 : n≤index i/2 := by unfold index;omega
  rw [machine,install,install,if_pos (by omega),if_pos (by omega),
    table,table,(p _ d0).2,(p _ (by omega : n≤index i/2+1)).1]

theorem western_period (i : Int) (l : i< -1194) :
    let x := install (fun _ => false) (table (fun _ => false) (fun _ => .hold))
    x (i-169422)=x i := by
  have a : index (i-169422)=index i+34 := by unfold index;omega
  have b : offset (i-169422)=offset i := by unfold offset;omega
  dsimp only
  rw [install,install,if_pos (by omega),if_pos l,a,b,table,table,
    show (index i+34)%2=index i%2 by omega,Unary.cell,Unary.cell,Unary.body,Unary.body,
    body,body,show (31+32*(index i+34))%34=(31+32*index i)%34 by omega,
    show (31+32*(index i+34)+19)%34=(31+32*index i+19)%34 by omega]

end Rule30.Grid.Revisit.PhaseCounter.Delay.Jump

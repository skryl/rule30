import Rule30.TagRelayStockBound
import Rule30.TagRelayHeadSource
import Rule30.TagRelayHeadKeys

/-! A codebook for the generated queue, with its actual first digit
always left in the high slot (inverted). After eight generated turns
the register uses the ordinary canonical queue encoding. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Ivy.Fifo (Word takeOne)

abbrev Stage := Fin 19
def stage (k : Nat) : Stage :=
  if l : k<13 then ⟨k,by omega⟩ else ⟨13+(k-13)%6,by omega⟩
def mode (k : Nat) : Mode :=
  if l : k<8 then ⟨k,by omega⟩ else ([11,11,8,9,10,8] : List Mode)[k%6]!
def book (k : Nat) (i : Value) : Word :=
  if k<8 then
    ([[
       [true,true],[true,true,false,false,true],[true,true,false,true],[true,true,false,true,false,false,true],[],[false,false,true],[false,true],[false,true,false,false,true]],
      [[true],[true,false,false,true],[true,false,true],[true,false,true,false,false,true],[],[false,true],[],[]],
      [[true],[],[],[],[],[false,true],[false,false,true],[false,true,false,false,true]],
      [[true],[],[],[true,false,false,true],[],[false,true],[false,false,true],[]],
      [[true],[true,true],[],[],[],[false,true],[false,false,true,true,true],[]],
      [[true],[],[true,false,true],[],[],[false,true],[],[false,true,true,true]],
      [[true],[],[true,true,true],[],[],[false,false,true],[],[false,true,false,false,true]],
      [[],[true,true],[true,false,false,true],[],[],[false,true],[],[]]] :
       List (List Word))[k]![i.val]!
  else Queue.tape i

/-- The orbit table below is a certificate only. Each physical map is
selected by mode, independently of the stored triple. -/
private def cert (s : Stage) (i : Value) : Value :=
  ([[0,1,2,3,4,5,6,7],
    [0,1,2,3,4,5,0,1],
    [4,6,5,7,4,0,4,6],
    [4,5,0,3,4,6,4,5],
    [4,0,1,6,4,5,4,0],
    [4,5,2,7,4,0,4,5],
    [4,0,7,2,4,5,4,0],
    [4,4,2,1,4,5,4,4],
    [4,4,5,0,4,0,4,4],
    [4,4,6,5,4,5,4,4],
    [4,4,0,6,4,6,4,4],
    [4,4,6,0,4,0,4,4],
    [4,4,0,5,4,5,4,4],
    [4,4,4,6,4,6,4,4],
    [4,4,4,0,4,0,4,4],
    [4,4,4,5,4,5,4,4],
    [4,4,4,6,4,6,4,4],
    [4,4,4,0,4,0,4,4],
    [4,4,4,5,4,5,4,4]] : List (List Value))[s.val]![i.val]!

def flow (i : Value) : Nat → Value
  | 0 => i
  | k+1 => advance (mode k) (flow i k)
def live (a b c : Bool) := c && (a==b)

set_option maxRecDepth 6000
set_option maxHeartbeats 20000000

private theorem finite (s : Stage) (i : Value) :
    let k := s.val
    let j := cert s i
    let u := advance (mode k) j
    u=cert (stage (k+1)) i ∧
    book (k+1) u=takeOne (app k) (book k j) ∧
    Hub.first j=showHead (book k j) ∧
    (book k j=[] ↔ j=4) := by decide +revert +kernel

private theorem offsets (k : Nat) :
    stage (k+1)=stage ((stage k).val+1) ∧ mode k=mode (stage k).val ∧
    app k=app (stage k).val ∧ book k=book (stage k).val ∧
    book (k+1)=book ((stage k).val+1) := by
  by_cases l : k<13
  · simp [stage,l]
  have h : (stage k).val=13+(k-13)%6 := by rw [stage,dif_neg l]
  have r : k%6=(stage k).val%6 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Fin.ext
    rw [stage,dif_neg (by omega),stage,dif_neg (by omega)]
    dsimp
    omega
  · rw [mode,dif_neg (by omega),mode,dif_neg (by omega),r]
  · apply congrArg program.rules
    apply Fin.ext
    change (3+k)%6=(3+(stage k).val)%6
    omega
  · funext i
    rw [book,if_neg (by omega),book,if_neg (by omega)]
  funext i
  rw [book,if_neg (by omega),book,if_neg (by omega)]

private theorem agrees (i : Value) (k : Nat) : flow i k=cert (stage k) i := by
  induction k with
  | zero => decide +revert +kernel
  | succ k h =>
    rw [flow,h,(offsets k).2.1,(offsets k).1]
    exact (finite _ _).1

theorem transition (i : Value) (k : Nat) :
    book (k+1) (flow i (k+1))=takeOne (app k) (book k (flow i k)) ∧
    Hub.first (flow i k)=showHead (book k (flow i k)) ∧
    (book k (flow i k)=[] ↔ flow i k=4) := by
  obtain ⟨_,m,f,g,w⟩ := offsets k
  rw [flow,agrees,m,f,g,w]
  exact (finite _ _).2

theorem queue (a b c : Bool) {ds : Word} (h : older ds) (k : Nat) :
    book k (flow (triple a b c) k)=source a b c ds (startOf ds+k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,released _ _ _ h]
    exact (by decide +kernel : ∀x y z,book 0 (flow (triple x y z) 0)=issued x y z) a b c
  | succ k ih =>
    rw [(transition _ _).1,ih,←Nat.add_assoc,source.step,issuedRule h]

theorem accurate (a b c : Bool) {ds : Word} (h : older ds) (k : Nat) :
    Hub.first (flow (triple a b c) k)=showHead (source a b c ds (startOf ds+k)) ∧
    (source a b c ds (startOf ds+k)=[] ↔ flow (triple a b c) k=4) := by
  rw [←queue _ _ _ h]
  exact (transition _ _).2

theorem canonical (k : Nat) (l : 8≤k) (i : Value) (v : Bool) :
    advance (mode k) (replaceFirst i v)=Permit.write (Permit.card (app k)) i v := by
  let m : Fin 6 := ⟨k%6,Nat.mod_lt _ (by decide)⟩
  have e : app k=Ivy.Fifo.table program (3+m.val) := by
    apply congrArg program.rules
    apply Fin.ext
    change (3+k)%6=(3+k%6)%6
    omega
  rw [e,mode,dif_neg (by omega)]
  exact (by decide +kernel : ∀u : Fin 6,∀j : Value,∀b : Bool,
    advance (([11,11,8,9,10,8] : List Mode)[u.val]!) (replaceFirst j b)=
      Permit.write (Permit.card (Ivy.Fifo.table program (3+u.val))) j b) m i v

def lifetime (a b c : Bool) : Nat := [0,0,2,7,2,7,13,0][4*a.toNat+2*b.toNat+c.toNat]!

theorem exhausted (a b c : Bool) (k : Nat) :
    flow (triple a b c) k=4 ↔ live a b c=false ∧ lifetime a b c≤k := by
  have z : ∀x y z,∀u : Stage,cert u (triple x y z)=4 ↔
      live x y z=false ∧ lifetime x y z≤u.val := by decide +kernel
  rw [agrees,z]
  have bound := (by decide : ∀x y z,lifetime x y z≤13) a b c
  apply and_congr_right;intro _
  rw [stage]
  split <;> dsimp <;> omega

theorem halting (a b c : Bool) {ds : Word} (h : older ds) :
    Halts CTS.next CTS.halted (CTS.initial program (seed a b c ds)) ↔ live a b c=false := by
  constructor
  · rintro ⟨k,z⟩
    change source a b c ds k=[] at z
    have e : source a b c ds (startOf ds+k)=[] := Stock.stays z (by omega)
    exact ((exhausted _ _ _ _).mp ((accurate _ _ _ h k).2.mp e)).1
  intro l
  exact ⟨startOf ds+lifetime a b c, (accurate _ _ _ h _).2.mpr
    ((exhausted _ _ _ _).mpr ⟨l,Nat.le_refl _⟩)⟩

theorem again (a b c : Bool) (h : live a b c=true) (j : Nat) :
    flow (triple a b c) (8+3*j)=0 ∧ app (8+3*j)=[false,false,true] := by
  have e : ∀x y z,live x y z=true → ∀s : Stage,8≤s.val → s.val%3=2 →
      cert s (triple x y z)=0 ∧ app s.val=[false,false,true] := by decide +kernel
  rw [agrees,(offsets _).2.2.1]
  apply e _ _ _ h
  all_goals unfold stage;split <;> dsimp <;> omega

end Rule30.TagRelay.Head

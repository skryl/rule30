import Rule30.BobbinHingeBound

/-! The synchronized truth-table compiler starts from literal copies of the input. Its first complete counter frame is generated inside the running queue. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Fifo.Gear.Counter.Coda (raw date)
open Fifo.Gear.Counter.Exit (rounds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Circuit (Program translate evaluate)
open Fifo.Circuit.Sync (board)
variable (q : Job) (f : Word → Bool)

def functions (n : Nat) : List ((Fin n → Bool) → Bool) :=
  List.ofFn fun i : Fin (width q) =>
    fun a => ((base q (f (List.ofFn a)))[i.val]?).getD false

def plan (n : Nat) := translate n (functions q f n)
def assign (x : Word) : Fin x.length → Bool := fun i => x[i.val]

theorem assembled (x : Word) : List.ofFn (assign x)=x := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ _
  rw [List.getElem_ofFn]
  rfl

theorem effective (x : Word) :
    evaluate (assign x) (plan q f x.length)=base q (f x) := by
  rw [plan,Fifo.Circuit.translated,functions]
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,baseSize]
  intro i _ h
  rw [List.getElem_map,List.getElem_ofFn,assembled,List.getElem?_eq_getElem h]
  rfl

theorem arity (n : Nat) : (plan q f n).length=width q := by
  rw [plan,translate,List.length_map,functions,List.length_ofFn]

def offset (n : Nat) := Weft.lead n+Fifo.Circuit.Sync.date (plan q f n)+
    (14*width q+width q%5)
def seed (x : Word) := zeros (Weft.lead x.length)++board (assign x) (plan q f x.length)

private theorem prefixed (x : Word) (n k : Nat) :
    line source (zeros (Weft.lead n)++x) (Weft.lead n+k)=line source x k := by
  have e := Fifo.sweep (w:=zeros (Weft.lead n)++x) (x:=zeros (Weft.lead n)) (y:=x) (t:=0) rfl
  rw [Weft.lows,show Fifo.children []=[] from rfl,List.append_nil,zeros,copies.length,
    show [false].length=1 from rfl,Nat.one_mul,Nat.zero_add] at e
  have z : phase (Weft.lead n)=phase 0 := by
    apply Fin.ext
    change Weft.lead n%5=0
    unfold Weft.lead
    omega
  have u := Fifo.Circuit.follows (d:=0) (y:=x) z e k
  rw [Nat.zero_add] at u
  exact u

theorem aligned (x : Word) (i : Nat) :
    phase (offset q f x.length+i)=phase i := by
  have a {j : Nat} (k m : Nat) (e : phase j=0) :
      phase (Weft.lead k+j+(14*m+m%5)+i)=phase i := by
    have z : j%5=0 := congrArg Fin.val e
    apply Fin.ext
    change (Weft.lead k+j+(14*m+m%5)+i)%5=i%5
    unfold Weft.lead
    omega
  exact a x.length (width q) (Fifo.Circuit.Sync.phaseZero (assign x) (plan q f x.length))

theorem tracks (x : Word) {i : Nat} (h : width q≤i) :
    line source (seed q f x) (offset q f x.length+i)=line source (base q (f x)) i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e := Fifo.Circuit.Sync.continued (assign x) (plan q f x.length) k
  rw [effective,arity] at e
  rw [seed,show offset q f x.length+(width q+k)=Weft.lead x.length+
    (Fifo.Circuit.Sync.date (plan q f x.length)+(15*width q+width q%5)+k) by unfold offset;omega,
    prefixed,e]


end Rule30.ForwardLoom.Bobbin.Hinge

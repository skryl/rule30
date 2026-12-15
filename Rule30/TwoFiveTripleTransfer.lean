import Rule30.TwoFiveTripleAmount

/-!
The completed X packet is rewired directly into the four-way Y
entry. No successor amount is present on the lower tape. The same
device can be run inside any larger packet circuit.
-/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control
open PairLatch (value terminal)
open Tandem (subtract)
open Four (Amount returned)
set_option Elab.async false

def request (v : State) := Four.start (returned v)
def report (v : State) : State := if returned v=3 then 0 else 1

def transfer (u v : List Bool) :=
  ((serial 0 u).seq (Device.map request)).seq (Four.serial v)
def monitor (u v : List Bool) := (transfer u v).seq (Device.map report)
def order (u : List Bool) := returned (code (value u))
def entrance (u : List Bool) := turns 0 u.length+10

variable {x y : Row} {u v : List Bool}

theorem units (k : Amount) :
    (Four.B k).toNat+(Four.C k).toNat+(Four.F k).toNat=k.val := by
  decide +revert +kernel

theorem ordered (u : List Bool) : (order u).val=min (value u) 3 := by
  rw [order,Four.count,counted]

theorem balance (w : List Bool) (b c f : Bool) :
    let p := middle w b c
    value (subtract p f)+b.toNat+c.toNat+f.toNat=
    value w+2^w.length*((terminal w b).toNat+
      (terminal (subtract w b) c).toNat+(terminal p f).toNat) := by
  have d := Tandem.balance w b
  have e := Tandem.balance (subtract w b) c
  have g := Tandem.balance (middle w b c) f
  simp only [middle,Tandem.length] at e g
  dsimp only [middle]
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem difference (w : List Bool) (b c f : Bool) :
    let p := middle w b c
    (value (subtract p f)+b.toNat+c.toNat+f.toNat)%2^w.length=value w := by
  dsimp only
  rw [balance,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (PairLatch.bound _)]

theorem connect (a : 2≤u.length) (h : (transfer u v).Live x y (start 2)) :
    let z := frame x (entrance u)
    (∃ r, Active x r 0 u true true true) ∧
    (Four.serial v).Live z y (Four.start (order u)) := by
  obtain ⟨e,k⟩ := Device.Live.split
    (d:=(serial 0 u).seq (Device.map request)) (e:=Four.serial v) h
  have g := (Device.Live.split (d:=serial 0 u) (e:=Device.map request) e).1
  rw [Device.cost_seq,Device.cost_map,duration_all,Device.apply_seq,
    Device.apply_map,output _ a] at k
  exact ⟨⟨_,rfl,g⟩,k⟩

theorem written (a : 2≤u.length) (h : (transfer u v).Live x y (start 2)) :
    let z := frame x (entrance u)
    source x 0 u.length=u ∧ Four.source z v.length=v ∧
    (value (third x 0 u.length)+3)%2^u.length=value u ∧
    (value (Four.third z v.length)+min (value u) 3)%2^v.length=value v := by
  obtain ⟨⟨r,g⟩,e⟩ := connect a h
  obtain ⟨s,t,m,n⟩ := g.words
  obtain ⟨s',t',m',n'⟩ := Four.words e
  refine ⟨s,s',?_,?_⟩
  · rw [n,m,t,show ∀ x : Nat, x+3=x+true.toNat+true.toNat+true.toNat from fun _ => rfl]
    exact difference _ _ _ _
  rw [n',m',t',←ordered,←units,←Nat.add_assoc,←Nat.add_assoc]
  exact difference _ _ _ _

theorem required (a : 2≤u.length) (b : 2≤v.length) :
    (returned ((transfer u v).action (start 2))).val=3-(min (value u) 3-value v) := by
  rw [transfer,Device.apply_seq,Device.apply_seq,Device.apply_map,output u a,request,
    Four.exact _ b,Four.count,counted]

theorem accepts (a : 2≤u.length) (b : 2≤v.length) :
    (monitor u v).action (start 2)=0 ↔ min (value u) 3≤value v := by
  rw [monitor,Device.apply_seq,Device.apply_map,report]
  have e := required a b
  split
  · rename_i h
    rw [h,show (3:Amount).val=3 by rfl] at e
    exact iff_of_true rfl (by omega)
  rename_i h
  have z : (returned ((transfer u v).action (start 2))).val≠3 := fun v => h (Fin.ext v)
  exact iff_of_false (by decide) (by omega)

theorem cost_all (a : 2≤u.length) (b : 2≤v.length) :
    (monitor u v).cost=7*(u.length+v.length)+46 := by
  have e := (time (u.length-2)).2
  rw [show u.length-2+2=u.length by omega] at e
  rw [monitor,transfer,Device.cost_seq,Device.cost_seq,Device.cost_seq,
    Device.cost_map,Device.cost_map,duration_all,Four.duration_all _ b]
  omega

theorem detects (a : 2≤u.length) (b : 2≤v.length) (t : Nat) :
    detector.fires (run ((monitor u v).board (start 2)) t) ↔
      t=13*(2049*(7*(u.length+v.length)+152))+4 ∧ min (value u) 3≤value v := by
  rw [Device.pulse,accepts a b]
  unfold Device.date Device.delay Device.turns
  rw [cost_all a b]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.Feedback.Five.Triple

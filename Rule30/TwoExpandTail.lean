import Rule30.TwoExpandFlight

/-! Effective finite encodings on the common period-816 western
tail and a blank eastern tail. -/
namespace Rule30.Two.Expand.Road
open Motion ReturnMemory Reflect
open Echo (Speed)
variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k n : Nat}

theorem forwardTail {a : Nat} (e : Tailed y a) (k : Nat) :
    Tailed (route y k 0) (a+2888+1439*k) := by
  induction k with
  | zero =>
    have f := ((e.code_of back).place_of join).code_of ReturnMemory.turn
    rw [show a+2888+1439*0=a+144*14+8+144*6 by omega]
    exact f
  | succ k ih =>
    let m := a+2888+1439*k-1
    rw [show a+2888+1439*k=m+1 by unfold m;omega] at ih
    rw [show a+2888+1439*(k+1)=m+144*10 by unfold m;omega]
    exact ih.omit_of.code_of forward

def Leg.width : Leg → Nat
  | .bend g k => 2895+1439*k+144*g.script.length
  | .glide => 1446
  | .hop => 2022

theorem legTail {a : Nat} (e : Tailed y a) (c : Leg) :
    Tailed (c.load y) (a+c.width) := by
  cases c with
  | hop => exact (e.code_of back).place_of hop
  | glide => exact (e.code_of FastReturn.glide).place_of FastReturn.shoulder
  | bend g k =>
    have r := (((forwardTail e k).place_of g.rear).code_of g.script).place_of g.front
    have u : g.rear.length+g.front.length=7 := by cases g <;> rfl
    rw [Leg.width,show a+(2895+1439*k+144*g.script.length)=
      a+2888+1439*k+g.rear.length+144*g.script.length+g.front.length by omega]
    exact r

def width : Path → Nat
  | [] => 0
  | c::p => width p + c.width

theorem tail {a : Nat} (e : Tailed y a) (p : Path) : Tailed (load p y) (a+width p) := by
  induction p with
  | nil => exact e
  | cons c p ih =>
    rw [width,←Nat.add_assoc]
    exact legTail ih c

theorem west (v : Speed) (n : Nat) :
    Tailed (repeatTape v n destination) (296+width (lane v)*n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact tail ih _

@[irreducible] def size (v : Speed) (n : Nat) :=
  296+width (lane v)*n+width (start v)+2888+1439*(78*(n+1))

theorem background (v : Speed) (n : Nat) : Tailed (routeTape v n destination) (size v n) := by
  unfold size routeTape
  exact forwardTail (tail (west v n) _) _

theorem size_eq (v : Speed) (n : Nat) : size v n=296+144*duration v n := by
  have h : width (lane v)=144*period v+78 ∧ width (start v)+2888=144*period v+78 := by
    cases v <;> decide +kernel
  unfold size duration
  rw [h.1]
  cases v <;> simp only [period] at * <;> omega

def encoding (plan : List Bool → Speed × Nat) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w :=
    let (v,n) := plan w.tail
    1-↑(size v n)
  data w :=
    let (v,n) := plan w.tail
    List.ofFn fun i : Fin (size v n+13) =>
      seed v n destination (w.head?.getD false) (1-↑(size v n)+i.val)

theorem physical (plan : List Bool → Speed × Nat) (w : List Bool) :
    (encoding plan).row w=seed (plan w.tail).1 (plan w.tail).2 destination (w.head?.getD false) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  have l : 1≤size (plan w.tail).1 (plan w.tail).2 := by unfold size;omega
  split
  · rename_i h
    rw [Latched.left_at,←background (plan w.tail).1 (plan w.tail).2]
    simp only [seed,if_pos (by omega : i≤0)]
    congr 1;omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  simp [Period.read,seed,if_neg (by omega : ¬i≤0),if_neg (by omega : ¬i≤13)]

theorem delivered (v : Speed) (n : Nat) (b : Bool) (t : Nat) :
    FastReturn.alarm.fires (Rule30.run (seed v n destination b) (duration v n+t)) ↔
      t%17=0 ∧ b=true := by
  have h := (launch v n destination b).arrive
  rw [run_add]
  exact FastReturn.restored ((h.data.landed h.left).run t)

end Rule30.Two.Expand.Road

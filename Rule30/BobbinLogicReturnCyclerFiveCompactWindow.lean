import Rule30.BobbinLogicReturnCyclerFiveCompactRead

/-!
Seven fixed binary positions after the pop distinguish every next
digit modulo 25. They are all in the first 14 bits of the queue on
two consecutive sweep boundaries. The readout supplies no input.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def probes (x y : Word) : List (Option Bool) :=
  [x[2]?,x[3]?,x[7]?,y[3]?,y[7]?,y[8]?,y[13]?]

def code (n : Nat) : List (Option Bool) :=
  [([false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true] : Word)[n]?,
   ([false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false] : Word)[n]?,
   ([true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false] : Word)[n]?,
   ([false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false] : Word)[n]?,
   ([true,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,false,true] : Word)[n]?,
   ([false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true] : Word)[n]?,
   ([false,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,false,false,false,false,false,false,false] : Word)[n]?]

theorem distinct (i j : Fin 25) (h : code i.val=code j.val) : i=j := by
  decide +revert +kernel

def expose (w : Tape) (p : Digit) := (Exact.sendFast p w).ones

def front (w : Tape) (p : Digit) := expose (expose w 4) p

def view (w : Tape) (p q : Digit) :=
  probes (children (front w p)) (children (expose (front w p) q))

theorem tabulate (p q : Digit) :
    view (store 6) p q=code (decode p q) ∧
    7 < (children (front (store 6) p)).length ∧
    13 < (children (expose (front (store 6) p) q)).length := by
  decide +revert +kernel

theorem append {x y : Word} (l : 7<x.length) (h : 13<y.length) (u v : Word) :
    probes (x++u) (y++v)=probes x y := by
  simp only [probes,List.getElem?_append_left (show 2<x.length by omega),
    List.getElem?_append_left (show 3<x.length by omega),List.getElem?_append_left l,
    List.getElem?_append_left (show 3<y.length by omega),
    List.getElem?_append_left (show 7<y.length by omega),
    List.getElem?_append_left (show 8<y.length by omega),List.getElem?_append_left h]

theorem exposeAppend (u v : Tape) (p : Digit) :
    expose (u++v) p=expose u p++expose v (send p u).write := by
  simp only [expose,Exact.sendFast.eq,send.append,pre]

theorem displayed (w : Tape) (p q : Digit) :
    view (store 6++w) p q=code (decode p q) := by
  obtain ⟨h,l,j⟩ := tabulate p q
  rw [←h]
  unfold view front
  simp only [exposeAppend,children,List.flatMap_append]
  exact append l j _ _

def panels (n : Nat) :=
  let u := Exact.sendFast 4 (store (2*n)++final)
  view (store (2*n)++final) u.write (Exact.sendFast u.write u.ones).write

theorem first (k : Fin 3) : panels k.val=code k.val := by decide +revert +kernel

theorem measured (n : Nat) : panels n=code (n%25) := by
  by_cases h : n<3
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact first ⟨n,h⟩
  obtain ⟨r,l⟩ := Nat.exists_eq_add_of_le (show 6≤2*n by omega)
  have a : store (2*n)++final=store 6++(store r++final) := by
    rw [l,store,Action.rep.add,List.append_assoc]
    rfl
  dsimp only [panels]
  rw [a,displayed,←a,Exact.sendFast.eq,Exact.sendFast.eq,←identify]
  rfl

def lights (n : Nat) :=
  let w := input n
  probes (line source w (stamp w 23)) (line source w (stamp w 24))

theorem visible (n : Nat) : lights n=code (n%25) := by
  rw [←measured]
  unfold lights
  dsimp only
  conv => lhs;arg 1;rw [show 23=22+1 from rfl,stamp,produced,Fifo.exact,
      input,tape,Energy.install,show 22=20+2 from rfl,turns.add _ 20 2,←board,next]
  conv => lhs;arg 2;rw [show 24=23+1 from rfl,stamp,produced,Fifo.exact,
      input,tape,Energy.install,show 23=20+3 from rfl,turns.add _ 20 3,←board,next]
  simp only [panels,view,front,expose,Exact.sendFast.eq]
  rfl

theorem separates (m n : Nat) : lights m=lights n ↔ m%25=n%25 := by
  rw [visible,visible]
  exact ⟨fun h => congrArg Fin.val (distinct ⟨m%25,by omega⟩ ⟨n%25,by omega⟩ h),
    congrArg code⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact

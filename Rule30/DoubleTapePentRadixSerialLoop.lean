import Rule30.DoubleTapePentRadixSerialAdd

/-!
The two serial choices reach the stationary return, with the same
unread controls. The next label determines the complete future
column at −535, starting from the second read.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
open Two.Feedback Control Routing.Op Ruler
open Five.Guarded (after_after)
open Beat (trace)
set_option Elab.async false

def between (p : Cycle) (i : Nat) :=
  Dense.load (Clock.turnAt p i).tape (supply 464 (Clock.tail p i))
def moment (i : Nat) := 6566*i+550
def portAt (p : Cycle) (s : State) (i : Nat) := run (Clock.board p s) (moment i)
def out (p : Cycle) (i : Nat) (a b : Bool) := decode ((Clock.turnAt p i).action (sum a b))
def column (p : Cycle) (s : State) (i : Nat) (a b : Bool) (t : Nat) :=
  if t≤moment i then trace (Clock.board p s) t
  else trace (entered (portAt p s i) a b) (t-(moment i+1))

variable {p : Cycle} {s r : State} {i t : Nat} {x : Row} {a b : Bool}

theorem opened (h : Clock.state p s i=2) : Contact (portAt p s i) (between p i) := by
  have z := Clock.live p s i
  rw [h] at z
  have a := Loop.released (p:=Clock.stream p i) z.prepared z.2
  rw [Loop.drift,Clock.regular p i] at a
  change (device.seq (Clock.turnAt p i)).Live (port (run (Clock.board p s) (6566*i)) 41)
    (supply 464 (Clock.tail p i)) 2 at a
  have c : Released (run (run (Clock.board p s) (6566*i)) 533) (between p i) := by
    have e (y : Row) : port y 41=shift (run y 533) (-248) := by
      rw [at533]
      funext j
      rw [Five.Guarded.after,shift,frame,shift]
      congr 1;omega
    rw [e] at a
    exact a.split.1
  have l := c.contact
  rw [←run_add,←run_add,show 6566*i+533+17=moment i by rfl] at l
  exact l

theorem Contact.answer (h : Contact x (between p i)) (a b : Bool) :
    PeriodTest.Answer (run (entered x a b) 112) (Clock.tail p i) (out p i a b) := by
  have c := (Clock.turnAt p i).run (h.add a b)
  change Five.Held (Recurrent.frame _ (Clock.turnAt p i).cost) _ _ at c
  rw [show (Clock.turnAt p i).cost=7 from Clock.cost _ _] at c
  have e (w : Row) :
      Recurrent.frame (shift (run w 21) (-266)) 7=shift (run w 112) (-308) := by
    funext j
    change run (fun k => run w 21 (k-266)) 91 (j-42)=run w 112 _
    rw [Recurrent.translate,←run_add]
    congr 1;omega
  rw [e] at c
  rw [PeriodTest.Answer,out,encode_decode]
  exact c

theorem Contact.send (h : Contact x (between p i)) (a b : Bool) :
    Stream.Ready (Clock.stream p) (i+1) (run (entered x a b) 6015) (out p i a b) := by
  have e := Pent.send (q:=out p i a b) (d:=464) (y:=Clock.tail p i) (h.answer a b)
  dsimp only at e
  rw [PeriodTest.align,Three.Cards.run_after,after_after,after_after,
    show 112+(0+(455+Quad.time 464))=6015 by rfl,
    show 112+(308+(611+Quad.cells 464))=6015 by rfl,←Three.Cards.run_after] at e
  exact e

theorem Contact.agree (h : Contact x (between p i)) (c d : Bool)
    (e : out p i a b=out p i c d) (t : Nat) :
    trace (entered x a b) t=trace (entered x c d) t := by
  by_cases l : t<112
  · apply light_cone
    intro j _ hj
    rw [entered,entered,put,put,if_neg (by omega),if_neg (by omega),second,second]
    exact light_cone (fun k _ hk => by rw [put,put,if_neg (by omega),if_neg (by omega)])
  by_cases u : t<6015
  · have g := (h.answer a b).same (h.answer c d)
      (Stream.supply (Clock.stream p) (i+1)) (by rw [e]) (t:=t-112) (by omega)
    rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega)] at g
    exact g
  have f := h.send a b
  rw [e] at f
  have g := PeriodTest.same (Clock.regular p) f (h.send c d) (t-6015)
  rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega)] at g
  exact g

theorem unchanged (h : Clock.state p s i=2) (t : Nat) :
    column p s i false true t=trace (Clock.board p s) t := by
  rw [column,(opened h).natural]
  split
  · rfl
  rw [trace,trace,portAt,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]

theorem reversed (h : Clock.state p s i=2) (t : Nat) :
    column p s i true false t=trace (Clock.board p s) t := by
  rw [←unchanged h t,column,column,(opened h).agree false true
    (a:=true) (b:=false) (by rfl)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial

import Rule30.QueueDialQuintDouble
import Rule30.PentaTriadProgram

/-! Each Triad visit has five stages. One raw bit enters at stage zero. Three raw bits leave at stages two, three and four. Two independent bits circulate on opposite parities. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

variable {Q : Type} {S : Nat}

def input (j : Nat) := 5*j
def emit (j : Nat) (i : Fin 3) := 5*j+2+i.val
def arrival (S j : Nat) (i : Fin 3) := S+3*j+i.val
def target (S j : Nat) (i : Fin 3) := input (arrival S j i)

theorem triadLength (s : Two.Config Q) :
    (Triad.beginAt s).length=2*((Counter.numeral false s.x).length+
      (Counter.numeral false s.y).length+3) := by
  simp only [Triad.beginAt,Triad.encoded,List.length_map,Counter.input,
    Counter.block,Counter.wing,Counter.run,Counter.mirror,List.length_reverse,
    Counter.middle,List.length_append,List.length_cons,List.length_nil]
  omega

theorem delay (S j : Nat) (i : Fin 3) :
    target S j i+2=emit j i+5*S+10*j+4*i.val := by
  unfold target input arrival emit;omega

theorem addresses (h : 2≤S) (j : Nat) (i : Fin 3) :
    input j<emit j i ∧ emit j i<input (j+1) ∧ input (j+1)<target S j i := by
  unfold target input arrival emit
  omega

theorem entry (h : Ready x a b) (j : Nat) : read x (input j)=pick a b j := by
  rw [pin h,input,pick,pick,show 5*j%2=j%2 by omega]

theorem outgoing (h : Ready x a b) (j : Nat) (i : Fin 3) :
    read x (emit j i)=pick a b (j+i.val) := by
  rw [pin h,emit,pick,pick,show (5*j+2+i.val)%2=(j+i.val)%2 by omega]

theorem sent (h : Ready x a b) (l : 2≤S) (g : S%2=0) (j : Nat) (i : Fin 3) :
    read x (target S j i)=read x (emit j i) ∧
    replay x (emit j i) (target S j i)= !read x (emit j i) := by
  have r := addresses l j i
  have q : emit j i%2=target S j i%2 := by unfold target input arrival emit;omega
  have m : read x (target S j i)=read x (emit j i) := by
    rw [pin h,pin h,pick,pick,q]
  exact ⟨m,by rw [sensitivity h _ _ (by omega),if_pos q,m]⟩

theorem pair (h : Ready x a b) (l : 2≤S) (g : S%2=0) (j : Nat) (d e : Bool) (i : Fin 3) :
    answer x (emit j 0) d e (target S j i)=
      (read x (emit j i) ^^ if i.val=1 then e else d) := by
  have z : emit j 0=5*j+2 := rfl
  have p : emit j 0+1<target S j i := by unfold target input arrival;omega
  rw [independent h _ _ _ _ p,(sent h l g j i).1,z]
  unfold target input arrival
  split <;> split <;> first | rfl | omega

theorem affine (s : Two.Config Q) (a b : Bool) (j : Nat) (i : Fin 3) :
    let n := (Triad.beginAt s).length
    let x := board a b
    let v := target n j i
    read x (input j)=pick a b j ∧ read x (emit j i)=pick a b (j+i.val) ∧
    read x v=read x (emit j i) ∧ replay x (emit j i) v=(!read x (emit j i)) ∧
    ∀d e,answer x (emit j 0) d e v=(read x (emit j i) ^^ if i.val=1 then e else d) := by
  have len := triadLength s
  have h := installed a b
  obtain ⟨m,p⟩ := sent h (S:=(Triad.beginAt s).length) (by omega) (by omega) j i
  exact ⟨entry h j,outgoing h j i,m,p,fun d e => pair h (by omega) (by omega) j d e i⟩

end Rule30.Penta.Dial.Quint

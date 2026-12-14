import Rule30.WatchDuetLoop

/-!
Flip just the upper register of state two. The first command
restores a valid but changed state. The swapped register is then
the other bit of the next update. This change survives forever
in the closed loop. In the finite example it turns permanent
silence into a stationary report.
-/
namespace Rule30.Watched.Control.Motion.Duet

open Store FeedRail
open Twelve.Guard (deadline)
open Fifteen.Relay.Flip (translated)

def alter (x : Nat) := x ^^^ 2^35

theorem altered (p : Rail) (x : Nat) :
    Watched.flip (build p x) 36=build p (alter x) :=
  Fifteen.toggle p 0 x 35

set_option maxHeartbeats 10000000 in
private theorem test :
    check 3 42 (· == word 1) (packet .turn) ⟨42,[alter (word 2)]⟩=true := by decide +kernel

variable {x : Nat}

theorem changed (h : Holds x 2) :
    legal (packet .turn) (alter x)=true ∧ Holds (result (packet .turn) (alter x)) 1 := by
  have a : alter x%2^42=alter (word 2) := (Fifteen.changed h 35).trans rfl
  obtain ⟨b,c⟩ := sound (p:=⟨42,[alter (word 2)]⟩) (x:=alter x)
    (List.mem_singleton.mpr a) test
  exact ⟨b,beq_iff_eq.mp c⟩

theorem reversed (h : Holds x 2) :
    legal (text [carry]) (alter x)=true ∧ Holds (result (text [carry]) (alter x)) 1 := by
  obtain ⟨a,b⟩ := changed h
  obtain ⟨u,v⟩ := execute b [.cycle,.cycle]
  obtain ⟨_,_,_,c,d⟩ := join (packet .turn) (emit [.cycle,.cycle]) (fun _ => false) (alter x)
  rw [text,carry_word,show emit [.turn,.cycle,.cycle]=packet .turn++emit [.cycle,.cycle] by
    simp [emit],c,d,a,u]
  exact ⟨rfl,v⟩

theorem pose (m : Program) (cs : List Nat) (x : Nat) :
    Watched.flip (load m x cs) (↑(origin m)+36)=load m (alter x) cs := by
  rw [load,start,←shifts,origin,translated,altered,load,start,←shifts]

theorem finite (h : Holds x 2) :
    let z := full (text [carry]) x []
    z 6640=false ∧ z 6672=true ∧
    ¬alarm.eventually z ∧ First (Watched.flip z 6672) 16721 := by
  have e : time (text [carry])=790 := carry_size.2
  have a : deadline (time (text [carry]))=16720 := by rw [e];decide
  have b : origin (text [carry])=6636 := by
    rw [origin,e,show width (text [carry])=276 from carry_size.1];decide
  obtain ⟨c,d⟩ := run_ok h [carry]
  obtain ⟨g,v⟩ := reversed h
  have off : ¬alarm.eventually (full (text [carry]) x []) := Motion.schedule c d.tag []
  have on : First (full (text [carry]) (alter x) []) (deadline (time (text [carry]))+(100*0+1)) :=
    Motion.schedule g v.tag []
  rw [a] at on
  refine ⟨?_,?_,off,?_⟩
  · rw [full,load,start,←shifts,shift,←origin,b]
    exact (entry h _).1
  · rw [full,load,start,←shifts,shift,←origin,b]
    exact (entry h _).2
  rw [full,show (6672:Int)=↑(origin (text [carry]))+36 by rw [b];decide,pose]
  exact on

theorem modified_return (h : Holds x 2) :
    let z := forever [carry] x
    let y := result (text [carry]) (alter x)
    Holds y 1 ∧ shift 276 (run (Watched.flip z 36) 790)=forever [carry] y := by
  obtain ⟨u,v⟩ := reversed h
  have p : 0<width (text [carry]) := by change 0<travel [carry];rw [carry_size.1];decide
  have a := Loop.restore p u
  rw [show width (text [carry])=276 from carry_size.1,
    show time (text [carry])=790 from carry_size.2] at a
  dsimp only
  rw [forever,Loop.source,altered]
  exact ⟨v,a⟩

private theorem alternating (k : Nat) :
    let a := state [carry] 0 k
    let b := state [carry] 1 k
    first b=(first a ^^ decide (k%2=0)) ∧ second b=(second a ^^ decide (k%2=1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only [state,compute] at ih ⊢
    rw [(carry_bits _).1,(carry_bits _).1,(carry_bits _).2,(carry_bits _).2,ih.1,ih.2]
    rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
    · simp [h,show (k+1)%2=1 by omega]
    simp [h,show (k+1)%2=0 by omega]

theorem lasting (h : Holds x 2) (k : Nat) :
    let z := forever [carry] x
    let y := Watched.flip z 36
    let t := (k+1)*790
    let i : Int := -↑((k+1)*276)
    run y t (i+4)=(run z t (i+4) ^^ decide (k%2=0)) ∧
      run y t (i+36)=(run z t (i+36) ^^ decide (k%2=1)) := by
  have p : 0<travel [carry] := by rw [carry_size.1];decide
  have g : shift 276 (run (forever [carry] x) 790)=forever [carry] (result (text [carry]) x) := by
    have a := (again p h 1).2
    simpa only [rounds,offset,Nat.one_mul,carry_size.1,carry_size.2,advanceWord] using a
  have u : Holds (result (text [carry]) x) 0 := (run_ok h [carry]).2
  obtain ⟨v,e⟩ := modified_return h
  have c := cells p u k
  have d := cells p v k
  dsimp only at c d
  rw [←g] at c
  rw [←e] at d
  simp only [rounds,offset,carry_size.1,carry_size.2,moved,shift,←run_add] at c d
  dsimp only
  rw [Nat.succ_mul,Nat.add_comm,
    show ∀ i : Int, -↑((k+1)*276:Nat)+i=i-↑(k*276:Nat)-↑(276:Nat) by intros;rw [Nat.succ_mul];omega,
    show ∀ i : Int, -↑((k+1)*276:Nat)+i=i-↑(k*276:Nat)-↑(276:Nat) by intros;rw [Nat.succ_mul];omega,
    c.1,c.2,d.1,d.2]
  exact alternating k


theorem repeated (n : Nat) : state [carry] 2 (4*n)=2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,state,state,state,state,ih]
    rfl

theorem recurrent (h : Holds x 2) (n k : Nat) :
    let i : Int := -↑((4*n)*276)
    let z := run (forever [carry] x) ((4*n)*790)
    let y := Watched.flip z (i+36)
    let t := (k+1)*790
    let j : Int := i-↑((k+1)*276)
    z (i+4)=false ∧ z (i+36)=true ∧
    run y t (j+4)=(run z t (j+4) ^^ decide (k%2=0)) ∧
      run y t (j+36)=(run z t (j+36) ^^ decide (k%2=1)) := by
  have p : 0<travel [carry] := by rw [carry_size.1];decide
  obtain ⟨u,e⟩ := again p h (4*n)
  rw [repeated] at u
  have a := cells p h (4*n)
  rw [repeated] at a
  simp only [offset,rounds,carry_size.1,carry_size.2] at a e
  let j := (4*n)*276
  let z := run (forever [carry] x) ((4*n)*790)
  have d := translated (-↑j+36) j z
  rw [show ↑j+(-↑j+36:Int)=36 by omega] at d
  have b := lasting u k
  dsimp only at b ⊢
  rw [←e,d] at b
  simp only [moved,shift] at b
  have f (i : Int) : -↑j+i=i-↑j := by omega
  have g (i m : Int) : -↑j-m+i= -m+i-↑j := by omega
  rw [f 4,f 36,g,g]
  rw [f 36] at d
  simp only [z,f 36] at b
  exact ⟨a.1,a.2,b⟩

end Rule30.Watched.Control.Motion.Duet

import Rule30.LampStopBorrowDoubleRead
import Rule30.LampStopBorrowCut

/-!
One tick into an arbitrary block the first difference is a literal
cell. Changing that one cell steers both the second subtraction
and the entire remainder. All operands are held fixed.
-/
namespace Rule30.LampStop.Borrow.Double
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def rest (q : Bool) : List Digit := [(false,q),(q,q),(q,q),(q,q),(false,false)]

def Open (x : Row) (p : Int) (q r h : Bool) (w : List Bool) :=
  Reads x (p-2) 0 (rest q ++ program w) ∧
  readAt x p 0=(false,r) ∧ (∃y,readAt x (p+2) 0=(true,y)) ∧
  readAt x (p+4) 1=(false,!h)

variable {x : Row} {j p : Int} {t : Nat} {g h q r : Bool} {w : List Bool}

theorem Ready.opened (a : Ready x j t g h (q::w)) :
    Open (run x (t+1)) (j-↑t) q (q ^^ g) h w := by
  obtain ⟨e,y,s⟩ := a
  have k := (block e s).1
  simp only [line,state,Prod.mk.injEq] at k s
  refine ⟨?_,?_,⟨y,?_⟩,?_⟩
  · intro n l
    rw [Nat.zero_add,show j-↑t-2=j-1-↑(t+1:Nat) by omega,later,
      show t+1+n=t+(n+1) by omega,e _ (by rw [program,packet];simpa [rest] using l)]
    rfl
  · rw [show j-↑t=j+1-↑(t+1:Nat) by omega,later,Nat.add_zero]
    exact k.1
  · rw [show j-↑t+2=j+3-↑(t+1:Nat) by omega,later,Nat.add_zero]
    exact s.2.1
  rw [show j-↑t+4=j+5-↑(t+1:Nat) by omega,later]
  exact s.2.2

theorem Open.cell (a : Open x p q r h w) : x p=r := by
  simpa [readAt,run] using congrArg Prod.snd a.2.1

theorem Open.replace (a : Open x p q r h w) (e : Bool) :
    Open (put x p e) p q e h w := by
  obtain ⟨u,v,⟨y,b⟩,c⟩ := a
  have n : ∀i : Int,i≠p → put x p e i=x i := fun i l => by rw [put,if_neg l]
  refine ⟨?_,?_,⟨y,?_⟩,?_⟩
  · intro i l
    rw [←u i l,readAt,readAt]
    exact Prod.ext (light_cone (fun i _ _ => n i (by omega)))
      (light_cone (fun i _ _ => n i (by omega)))
  · have m : x (p-1)=false := by simpa [readAt,run] using congrArg Prod.fst v
    simp only [readAt,run,Int.natCast_zero,Int.sub_zero,n (p-1) (by omega),m,
      show put x p e p=e by rw [put,if_pos rfl]]
  · rw [←b,readAt,readAt,run,run,n _ (by omega),n _ (by omega)]
  rw [←c,readAt,readAt]
  exact Prod.ext (light_cone (fun i _ _ => n i (by omega)))
    (light_cone (fun i _ _ => n i (by omega)))

theorem Open.observe (a : Open x p q r h w) :
    line x (p-1) 0=((false,r),(true,!r),(r,r ^^ h)) := by
  obtain ⟨_,u,⟨y,v⟩,z⟩ := a
  have b := localStep x (p+1) 0
  rw [show p+1+1=p+2 by omega,show p+1-1=p by omega,u,v] at b
  have c := localStep x (p+3) 1
  rw [show p+3+1=p+4 by omega,show p+3-1=p+2 by omega,b,z] at c
  rw [line,show p-1+1=p by omega,show p-1+3=p+2 by omega,show p-1+5=p+4 by omega,u,b,c]
  cases r <;> cases h <;> cases y <;> rfl

theorem Open.finish (a : Open x p q r h w) :
    Ready x (p-1) 5 (r && !q) (h && !r) w := by
  have k : Reads x (p-1-1) 0 (rest q++program w) := by
    rw [show p-1-1=p-2 by omega];exact a.1
  obtain ⟨f,u⟩ := follow (j:=p-1) (rest q) _ k
  refine ⟨u,!(r && !q),?_⟩
  rw [a.observe] at f
  exact f.trans (by cases r <;> cases q <;> cases h <;> rfl)

end Rule30.LampStop.Borrow.Double

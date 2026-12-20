import Rule30.LampStopBankTwin

/-!
A raw cell immediately before Twin's separator supplies the
decrement branch. At that tick the diagnostic path changes only
this cell. Both paths expose their whole output pairs, and the
same stationary detector recognizes the selected and opposite
branches respectively at an exact date or never.
-/
namespace Rule30.LampStop.Bank.TwinGate
open TrackSpool
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2500000

def pin (x : Row) (n j : Nat) := run x (tick (n+j)) (site (2*n) (n-j))
def altered (x : Row) (n j : Nat) := trial x (2*n) (n+j) (n-j)

variable {Q : Type} (p : Program Q) (s : Two.Config Q) {u v : Twin.Bank} {x : Row}
  (l : Twin.Fit s u) (r : Twin.Fit s v) (h : Twin.mode (p s.pc)=.prefix)
  (west : ∀i<seam (Twin.load s.pc u v).length,x i=code (Twin.controller p) (Twin.load s.pc u v) i)
include l r h west

theorem observed :
    let n := (Twin.load s.pc u v).length
    let b := pin x n u.length
    b=decide (Twin.value s (Twin.axis (p s.pc))=0) ∧
    (∀i,altered x n u.length (tick (n+u.length)) i≠run x (tick (n+u.length)) i ↔
      i=site (2*n) (n-u.length)) ∧
    endPair (run x) n=⟨false,b⟩ ∧ endPair (altered x n u.length) n=⟨true,!b⟩ ∧
    (∀t,detector.fires (run x t) ↔ t=date (2*n) ∧ p (Twin.dest s.pc b (p s.pc))=.halt) ∧
    (∀t,detector.fires (altered x n u.length t) ↔ t=date (2*n) ∧
      p (Twin.dest s.pc (!b) (p s.pc))=.halt) := by
  let w := Twin.load s.pc u v
  let c := Twin.controller p
  let a := left p s.pc u v
  let d := right p s.pc v
  let f := testHead c w
  have y : ∀i<cut (a++d).length,x i=board zero (a++d) f i := by
    dsimp only [a,d]
    rw [←split p h,short]
    exact west
  have z : (a++d).length=2*w.length := by
    dsimp only [a,d]
    rw [←split p h,short]
  obtain ⟨la,ld⟩ : a.length=w.length+u.length ∧ d.length=w.length-u.length :=
    lengths p s.pc u v
  let b := bit (Twin.axis (p s.pc)) u
  have e := Twin.same l r (Twin.axis (p s.pc))
  have i : scan zero a=⟨b,false⟩ := before p e h
  have j : bit (Twin.axis (p s.pc)) v=b := by rw [bit,←e];rfl
  have o : scan ⟨b,false⟩ d=⟨false,b⟩ := by
    dsimp only [d];rw [after,j];cases b <;> rfl
  have m : scan (swapped ⟨b,false⟩) d=⟨true,!b⟩ := by
    change scan ⟨!b,false⟩ (right p s.pc v)=_
    rw [after,j];cases b <;> rfl
  have u1 := gate zero a d f y
  have u2 := reread zero a d f y (by simp [d,right])
  have u3 := openFires zero (a++d) f y
  have u4 := openRead (x:=x) zero (a++d) [] f (by rw [List.append_nil];exact y)
  dsimp only at u1 u2
  rw [z,la,ld,i,m] at u1 u2
  rw [List.append_nil,z,List.length_nil,join,i,o] at u4
  simp only [z,join,i,o] at u3
  have read : pin x w.length u.length=b := u1.1
  dsimp only
  change pin x w.length u.length=_ ∧ _
  dsimp only [w] at read
  rw [read]
  refine ⟨Twin.tested l _,only _ _ _ _,u4,u2,?_,?_⟩
  · intro t;exact (u3 t).trans (and_congr_right fun _ => verdict p h u v _)
  · intro t;exact (u1.2.2 t).trans (and_congr_right fun _ => verdict p h u v _)

theorem result :
    let n := (Twin.load s.pc u v).length
    let b := pin x n u.length
    b=decide (Twin.value s (Twin.axis (p s.pc))=0) ∧
    (∀t,detector.fires (run x t) ↔ t=date (2*n) ∧ p (Twin.dest s.pc b (p s.pc))=.halt) ∧
    (∀t,detector.fires (altered x n u.length t) ↔ t=date (2*n) ∧
      p (Twin.dest s.pc (!b) (p s.pc))=.halt) := by
  obtain ⟨a,_,_,_,d⟩ := observed p s l r h west
  exact ⟨a,d⟩

end Rule30.LampStop.Bank.TwinGate

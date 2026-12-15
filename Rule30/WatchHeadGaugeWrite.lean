import Rule30.WatchHeadGaugeProbe

/-! The zero-dependent address appears without inspecting the lag.
Three raw cells at a countdown visit direct the change of exactly
one of two target rays. Altering the first write on a diagnostic
copy exchanges the choices. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def Select (x : Row) (j : Int) (b : Bool) :=
  x (j-3)=true ∧ x (j-2)=false ∧ x (j-1)=b ∧ x j=true ∧ frame x 1 j=false

variable {x : Row} {j : Int} {k : Nat} {b : Bool}

theorem tick (x : Row) (j : Int) :
    frame x 1 j=(x j ^^ (x (j+1) || x (j+2))) := by
  change step x (j+1)=_
  rw [step,Int.add_sub_cancel,show j+1+1=j+2 by omega]
  rfl

theorem Probe.choose (h : Probe x j k) : Select (frame x 1) j (decide (0<k)) := by
  rcases h with ⟨a,c,d,e,f,g,i⟩
  refine ⟨?_,?_,?_,g,by rw [←add];exact i⟩
  · rw [tick,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,f,e,d]
    rfl
  · rw [tick,show j-2+1=j-1 by omega,show j-2+2=j by omega,e,d,a]
    rfl
  rw [tick,show j-1+1=j by omega,show j-1+2=j+1 by omega,d,a,c]
  cases k <;> simp

theorem Select.action (h : Select x j b) :
    frame x 1 (j-3)=(!b) ∧ frame x 2 (j-3)=b ∧ frame x 2 (j-2)=b := by
  rcases h with ⟨a,c,d,e,f⟩
  have u : frame x 1 (j-3)=(!b) := by
    rw [tick,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,a,c,d]
    cases b <;> rfl
  have v : frame x 1 (j-2)=true := by
    rw [tick,show j-2+1=j-1 by omega,show j-2+2=j by omega,c,d,e]
    cases b <;> rfl
  have w : frame x 1 (j-1)=(!b) := by
    rw [tick,show j-1+1=j by omega,d,e]
    cases b <;> rfl
  refine ⟨u,?_,?_⟩
  · rw [show 2=1+1 by rfl,add,tick,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,u,v]
    cases b <;> rfl
  rw [show 2=1+1 by rfl,add,tick,show j-2+1=j-1 by omega,show j-2+2=j by omega,v,w,f]
  cases b <;> rfl

theorem Probe.address (h : Probe x j k) :
    x (j-3)=false ∧ x (j-2)=true ∧
    run x 1 j=decide (0<k) ∧ run x 2 (j-1)=decide (k=0) ∧
    run x 3 j=decide (0<k) ∧ run x 3 (j+1)=decide (0<k) := by
  have v := h.choose.2.2.1
  have e := h.choose.action
  rw [←add,←add] at e
  simp only [frame,show j-1+↑(1:Nat)=j by omega] at v
  simp only [frame,show j-3+↑(1+1:Nat)=j-1 by omega,show j-3+↑(1+2:Nat)=j by omega,
    show j-2+↑(1+2:Nat)=j+1 by omega] at e
  refine ⟨h.2.2.2.2.1,h.2.2.2.1,v,?_,e.2⟩
  rw [show 2=1+1 by rfl,e.1]
  cases k <;> simp

def substitute (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i=j-1 then b else x i

theorem Select.substitute (h : Select x j b) (c : Bool) :
    Select (HeadGauge.substitute x j c) j c := by
  have e : frame (HeadGauge.substitute x j c) 1 j=frame x 1 j :=
    same (a:=j) (fun i l => if_neg (by omega)) 1 _ (Int.le_refl _)
  rcases h with ⟨a,d,_,g,y⟩
  unfold Select
  rw [e]
  simp [HeadGauge.substitute,a,d,g,y,show j-3≠j-1 by omega,show j-2≠j-1 by omega,
    show j≠j-1 by omega]

theorem Probe.redirect (h : Probe x j k) (c : Bool) :
    let y := substitute (frame x 1) j c
    frame y 1 (j-3)=(!c) ∧ frame y 2 (j-3)=c ∧ frame y 2 (j-2)=c :=
  (h.choose.substitute c).action

theorem Probe.persistent (h : Probe x j k) (t : Nat) :
    let y := substitute (frame x 1) j (decide (k=0))
    frame y t (j-1)≠frame x (1+t) (j-1) := by
  dsimp only
  rw [add]
  apply (Ruler.front (j:=j-1) _ t).1
  constructor
  · rw [substitute,if_pos rfl,h.choose.2.2.1]
    cases k <;> simp
  exact fun _ g => if_neg (by omega)

end Rule30.HeadGauge

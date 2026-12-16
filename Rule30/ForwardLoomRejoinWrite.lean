import Rule30.ForwardLoomRejoinTag

/-! The first part actually writes its ordinary packet when
supplied a 1. Additional raw groups delay the source command and
leave the physical contact fixed. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam

def firstAge (w : Word) := 279+4*w.length

theorem earlyEdit (b : Bool) (w : Word) :
    changeOne (run (input b w) 225)=run (input (!b) w) 225 :=
  Recall.switch (Recall.reached 5) b (false::zeros 25)
    (Recall.pre (Recall.wait 208) (rest w))

theorem placed (b : Bool) (w : Word) :
    let X := run (input b w) 240
    returned X=[false,false,!b,b] ∧
    Recall.result X=issued (after (source b w) (firstAge w)) ∧
    Recall.result X=(if b then loop else []) := by
  let p := Recall.pre (Recall.wait 208) (rest w)
  have e : returned (run (input b w) 240)=[false,false,!b,b] :=
    Recall.destination (Recall.reached 5) b false (zeros 25) p
  have f : Recall.result (run (input b w) 240)=(if b then loop else []) :=
    (Recall.produced (Recall.reached 5) b false (zeros 25) p).2.1
  let u := Recall.earlierBits 5
  let v := b::false::(zeros 25++w)
  have j : raw b w=u++v := by
    rw [raw,lead,Recall.data,List.append_assoc,List.cons_append,List.cons_append]
  have t : firstAge w=age (u++v) u 0+1 := by
    rw [←j,firstAge,age,steps,raw,List.length_append,length]
    have m : u.length=11 := Recall.timing 5
    omega
  dsimp only
  refine ⟨e,?_,f⟩
  rw [f,t,source,j,combine]
  have g : after (start (u++v)) (age (u++v) u 0)=entry true v 0 :=
    ((Recall.reached 5).path v).same
  rw [g];cases b <;> rfl

end Rule30.ForwardLoom.Rejoin

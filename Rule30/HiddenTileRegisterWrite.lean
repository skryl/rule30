import Rule30.HiddenTileRegisterPatch

/-! The two successive physical gates. First a generated bit is
combined with B by XOR. Then live neighboring bits D and C enter
the next ordinary local update. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits)
open Ruler (frame)

def sum (k : Nat) (w : Bits) (b : Bool) := b ^^ generated k w
def answer (k : Nat) (w : Bits) (b c d : Bool) := d ^^ (c || sum k w b)

variable {x y : Row} {k : Nat} {w : Bits} {b c d : Bool}

theorem lastDrive (k n : Nat) : drive (stage k n)=2 := by
  unfold drive lane clock
  rw [(tally k n).2.2]
  rfl

theorem Prepared.first (a : Prepared x k w b c d) (h : k≤w.count true+1) :
    run x (stage k w.length) (-3)=(c ^^ b) ∧ run x (stage k w.length) (-2)=b ∧
    run x (stage k w.length) (-1)=false ∧ run x (stage k w.length) 0=generated k w := by
  let J := write k w.length
  let s := stage k w.length
  have z : s+1=J := (tally k w.length).1
  have g (j : Nat) : run x s (-↑j-2)=Sweep.view drive (tape b c d) s 1 j := by
    have f := Sweep.trace a.low (u:=s) (fun _ l => a.upper.clock h l) s 1 z j (by omega)
    change frame x s (-↑J-↑j-1)=_ at f
    rwa [frame,show -(↑J:Int)-↑j-1+↑s= -↑j-2 by omega] at f
  have u := g 0
  have v := g 1
  unfold Sweep.view at u v
  rw [Restart.rewind,show drive s=2 from lastDrive k w.length] at u v
  refine ⟨?_,?_,a.upper.final h⟩
  · change run x s (-↑(1:Nat)-2)=_
    rw [v]
    cases c <;> cases b <;> rfl
  change run x s (-↑(0:Nat)-2)=_
  rw [u]
  cases b <;> rfl

theorem Prepared.saved (a : Prepared x k w b c d) (h : k≤w.count true+1) :
    ∀ i : Int, i< -1 → run x (write k w.length) i=tape b c d i := by
  intro i hi
  have u := (tally k w.length).1
  by_cases l : i= -2
  · obtain ⟨p,q,r,_⟩ := a.first h
    rw [l,←u,run,step,show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide,p,q,r]
    cases c <;> cases b <;> rfl
  let j := (-i-1).toNat
  have f := Sweep.trace a.low (u:=stage k w.length) (fun _ L => a.upper.clock h L)
    (write k w.length) 0 rfl j (by unfold j;omega)
  rw [frame,show -(↑(write k w.length):Int)-↑j-1+↑(write k w.length)=i by unfold j;omega,
    Sweep.view,Restart.rewind,show -(↑j:Int)-1=i by unfold j;omega] at f
  exact f

theorem Prepared.written (a : Prepared x k w b c d) (h : k≤w.count true+1) :
    run x (write k w.length) (-3)=d ∧ run x (write k w.length) (-2)=c ∧
    run x (write k w.length) (-1)=sum k w b := by
  have z := a.saved h
  refine ⟨z _ (by decide),z _ (by decide),?_⟩
  obtain ⟨_,f,g,e⟩ := a.first h
  rw [←(tally k w.length).1,run,step,show (-1:Int)-1= -2 by decide,
    show (-1:Int)+1=0 by decide,f,g,e]
  rfl

theorem deliver (a : ∀ i : Int, i< -1 → y i=tape b c d i) :
    ∀ i : Int, i< -2 → step y i=target i := by
  have z : ∀ i : Int, i< -2-↑(1:Nat) → run y 0 i=
      Restart.under (fun _ => pair d c) (-2) 1 target i := by
    intro i hi
    rw [run,a _ (by omega),tape,if_pos (by omega)]
  apply Restart.realized z
  intro r l j u
  rw [show r=0 by omega]
  rcases show j=0 ∨ j=1 by omega with e|e
  · rw [e,frame,run,a _ (by decide)]
    cases c <;> cases d <;> rfl
  rw [e,frame,run,a _ (by decide)]
  cases c <;> cases d <;> rfl

theorem verdict (r : Bool) (a : ∀ i : Int, i< -1 → y i=tape b c d i)
    (z : y (-1)=r) : detector.fires (step y) ↔ (d ^^ (c || r))=true := by
  have q : step y (-2)=(d ^^ (c || r)) := by
    rw [step,show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide,
      a (-3) (by decide),a (-2) (by decide),z]
    rfl
  rw [fires]
  constructor
  · intro bad
    have g := bad 192 (by decide)
    rw [show (-194:Int)+↑(192:Nat)= -2 by decide,q] at g
    exact g
  intro h i hi
  by_cases e : i=192
  · rw [e,show (-194:Int)+↑(192:Nat)= -2 by decide,q,h]
    rfl
  rw [deliver a _ (by omega),target,if_neg (by omega),
    show ((-194:Int)+↑i+194).toNat=i by omega]

theorem Prepared.result (a : Prepared x k w b c d) (h : k≤w.count true+1) :
    detector.fires (run x (write k w.length+1)) ↔ answer k w b c d=true :=
  verdict _ (a.saved h) (a.written h).2.2

end Rule30.HiddenTile.Register

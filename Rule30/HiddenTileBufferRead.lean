import Rule30.HiddenTileBufferFeed

/-! At the receiver the three control bits are zero. The live
state itself is written at −1 and then read by the fixed detector. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks plain)
open Register (drive tape detector fires mark)

variable {x : Row} {n t : Nat} {e : Bool}

theorem Final.leading (p : Final x n e) (s : 3≤n) :
    run x (spanTime n+9) (-3)=false ∧ run x (spanTime n+9) (-2)=false := by
  let t := spanTime n+9
  have g (j : Nat) : run x t (-↑j-2)=Sweep.view drive zeros t 1 j := by
    have f := Sweep.trace p.low (u:=t) (fun _ l => p.clock s l) t 1
      (by unfold t endTime;omega) j (by omega)
    rwa [frame,show -(↑(endTime n):Int)-↑j-1+↑t= -↑j-2 by unfold t endTime;omega] at f
  have u := g 0
  have v := g 1
  have z : drive t=2 := by
    unfold drive lane HiddenTile.clock
    rw [show t%17=9 by unfold t spanTime;omega]
    rfl
  unfold Sweep.view at u v
  rw [Restart.rewind,z] at u v
  exact ⟨v,u⟩

theorem Final.received (p : Final x n e) (s : 3≤n) :
    (∀ i : Int, i< -1 → run x (endTime n) i=zeros i) ∧
    run x (endTime n) (-1)=e := by
  obtain ⟨b,c⟩ := p.leading s
  obtain ⟨f,g⟩ := p.last s
  have z : endTime n=spanTime n+9+1 := by unfold endTime;omega
  constructor
  · intro i hi
    by_cases l : i= -2
    · rw [l,z,run,step,show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide,b,c,f]
      rfl
    let j := (-i-1).toNat
    have h := Sweep.trace p.low (u:=spanTime n+9) (fun _ l => p.clock s l)
      (endTime n) 0 rfl j (by unfold j;omega)
    rw [frame,show -(↑(endTime n):Int)-↑j-1+↑(endTime n)=i by unfold j;omega,
      Sweep.view,Restart.rewind,show -(↑j:Int)-1=i by unfold j;omega] at h
    exact h
  rw [z,run,step,show (-1:Int)-1= -2 by decide,show (-1:Int)+1=0 by decide,c,f,g]
  cases e <;> rfl

theorem Final.finalTicks (p : Final x n e) (s : 3≤n)
    (lo : endTime n-161≤t) (hi : t≤endTime n) :
    ¬detector.fires (run x t) := by
  let J := endTime n
  have v : 161≤J := by unfold J endTime spanTime;omega
  have f := Register.history (t:=J-161) (by
    have r : J%17=10 := by unfold J endTime spanTime;omega
    omega) (Register.checked false false false)
  obtain ⟨u,g,q⟩ := f.2 (J-t) (by unfold J;omega)
  rw [show J-161+161-(J-t)=t by unfold J;omega] at g
  intro bad
  rw [fires] at bad
  apply q
  intro i
  let j := 193-(J-t)-i.val
  have z := Sweep.trace p.low (u:=spanTime n+9) (fun _ l => p.clock s l)
    t (J-t) (by unfold J;omega) j (by unfold j J endTime at *;omega)
  have m := bad i.val (by omega)
  unfold zeros at z
  rw [frame,show -(↑(endTime n):Int)-↑j-1+↑t= -194+↑i.val by unfold j J;omega,
    g _ (by unfold j;omega),show 194-j-1=J-t+i.val by unfold j;omega,m] at z
  exact z.symm

theorem secondTag (h : detector.fires (run x t)) :
    Strip (frame x t) (-162-↑t) 13 Pace.mark := by
  rw [fires] at h
  have z : ∀ i : Fin 13, Register.mark.testBit (32+i.val)=Pace.mark.testBit i.val := by decide +kernel
  intro i hi
  rw [frame,show (-162:Int)-↑t+↑i+↑t= -194+↑(32+i) by omega,h _ (by omega)]
  exact z ⟨i,hi⟩

theorem Final.before (p : Final x n e) (s : 3≤n) (l : t<endTime n-161) :
    ¬detector.fires (run x t) := by
  obtain ⟨y,g,c,h⟩ := p.track
  intro bad
  have r := secondTag bad
  have q : Strip (frame y t) (-162-↑t) 13 Pace.mark := by
    intro i hi
    rw [←Ruler.same h t _ (by unfold boundary endTime spanTime at *;omega)]
    exact r i hi
  obtain ⟨w,d,_⟩ := plain n
  by_cases early : t<wait e
  · apply (g.hold c (by omega : t≤wait e)).clear _ _ _ q
    · rw [width_append,show width [middle]=78 by decide]
      unfold endTime spanTime at l
      unfold center
      omega
    unfold center
    omega
  obtain ⟨j,a,bs,u,m,b,_⟩ := (g.hot c).slice (t-wait e) (by unfold endTime spanTime at l;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : wait e≤t)] at u
  apply u.clear _ _ _ q
  · rw [width_append,show width [middle]=78 by decide]
    unfold endTime spanTime at l
    unfold center at *
    omega
  unfold center at *
  omega

theorem Final.correct (p : Final x n e) (s : 3≤n) (t : Nat) :
    detector.fires (run x t) ↔ t=endTime n+1 ∧ e=true := by
  rcases Nat.lt_trichotomy t (endTime n+1) with l|q|h
  · by_cases g : t<endTime n-161
    · exact iff_of_false (p.before s g) (by omega)
    exact iff_of_false (p.finalTicks s (by omega) (by omega)) (by omega)
  · rw [q,and_iff_right rfl]
    have u := p.received s
    have r := Register.verdict (b:=false) (c:=false) (d:=false) e u.1 u.2
    cases e <;> exact r
  apply iff_of_false _ (by omega)
  let v := t-(endTime n+1)
  rw [show t=endTime n+1+v by unfold v;omega,run_add]
  exact Register.after (Register.deliver (b:=false) (c:=false) (d:=false)
    (p.received s).1) (by unfold v;omega)

end Rule30.HiddenTile.Buffer

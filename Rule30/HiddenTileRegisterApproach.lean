import Rule30.HiddenTileRegisterCheckPast

namespace Rule30.HiddenTile.Register
open Ruler (frame)
open Curtain (size port time)
open Restart (Bits)
open Sweep (Across previous)

theorem phase {t n : Nat} (a : (t+n)%17=10) : drive (27-n%17)=drive t := by
  unfold drive lane clock
  rw [show (27-n%17)%17=t%17 by omega]

theorem history {b c d : Bool} {t n p : Nat} (a : (t+n)%17=10)
    (ok : check (packed b c d) n p=true) :
    Across drive (tape b c d) t n 194 p ∧
      ∀ u, u≤n → ∃ v, Across drive (tape b c d) (t+n-u) u 194 v ∧ veto u v := by
  induction n generalizing p t with
  | zero =>
    rw [check,decide_eq_true_eq] at ok
    have g : Across drive (tape b c d) t 0 194 p := by
      intro i hi
      rw [Sweep.view,Restart.rewind,goal b c d ⟨i,hi⟩,←ok.1,
        Nat.testBit_mod_two_pow,decide_eq_true (by omega : 194-i-1<194),Bool.true_and]
    refine ⟨g,?_⟩
    intro u hu
    rw [show u=0 by omega,Nat.add_zero,Nat.sub_zero]
    exact ⟨_,g,ok.2⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨m,s,r⟩,e⟩ := ok
    obtain ⟨x,z⟩ := ih (t:=t+1) (by omega) e
    rw [phase a] at s
    have g := previous x m s
    refine ⟨g,?_⟩
    intro u hu
    by_cases l : u≤n
    · rw [show t+(n+1)=t+1+n by omega]
      exact z u l
    rw [show u=n+1 by omega,show t+(n+1)-(n+1)=t by omega]
    exact ⟨_,g,r⟩

variable {x : Row} {k t : Nat} {w : Bits} {b c d : Bool}

theorem Prepared.finalTicks (a : Prepared x k w b c d) (h : k≤w.count true+1)
    (lo : write k w.length-161≤t) (hi : t≤write k w.length) :
    ¬detector.fires (run x t) := by
  let J := write k w.length
  have v : 161≤J := by unfold J write time Curtain.budget;omega
  obtain ⟨e,_,r⟩ := tally k w.length
  change stage k w.length+1=J at e
  have f := history (t:=J-161) (by omega) (checked b c d)
  obtain ⟨u,g,q⟩ := f.2 (J-t) (by unfold J;omega)
  rw [show J-161+161-(J-t)=t by unfold J at *;omega] at g
  intro bad
  rw [fires] at bad
  apply q
  intro i
  let j := 193-(J-t)-i.val
  have z := Sweep.trace a.low (u:=stage k w.length) (fun _ L => a.upper.clock h L)
    t (J-t) (by unfold J;omega) j (by unfold j J at *;omega)
  have m := bad i.val (by omega)
  rw [frame,show -(↑(write k w.length):Int)-↑j-1+↑t= -194+↑i.val by unfold j J;omega,
    g _ (by unfold j;omega),show 194-j-1=J-t+i.val by unfold j J;omega,m] at z
  exact z.symm

theorem Upper.before (a : Upper x k w) (h : k≤w.count true+1)
    (ht : t<write k w.length-161) : ¬detector.fires (run x t) := by
  obtain ⟨y,p,g⟩ := a
  have e := Curtain.shape w (17*k)
  have u : Pace.ticks (Curtain.line k w)+170*k=time k w.length+170*w.count true := by
    unfold Curtain.line time;omega
  have b := (Curtain.layout k w).1
  obtain ⟨j,r,bs,c,l,f,_⟩ := p.hot.slice (bs:=Curtain.line k w) t
    (by unfold write at ht;omega)
  intro bad
  rw [fires] at bad
  apply c.clear (-185-↑t)
  · rw [Pace.width_append,show Pace.width Balance.tail=234 by decide]
    unfold port at b
    unfold write at ht
    omega
  · unfold port at b
    omega
  have z : ∀ i : Fin 13, mark.testBit (32+i.val)=Pace.mark.testBit i.val := by decide +kernel
  intro i hi
  rw [show (-185:Int)-↑t+↑i= -162-↑t+↑i-23 by omega,
    ←above g _ _ (by unfold lip;omega),frame,
    show (-162:Int)-↑t+↑i+↑t= -194+↑(32+i) by omega,bad _ (by omega)]
  exact z ⟨i,hi⟩

theorem Prepared.before (a : Prepared x k w b c d) (h : k≤w.count true+1)
    (l : t≤write k w.length) : ¬detector.fires (run x t) := by
  by_cases e : t<write k w.length-161
  · exact a.upper.before h e
  exact a.finalTicks h (by omega) l

end Rule30.HiddenTile.Register

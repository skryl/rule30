import Rule30.HiddenTileCurtainLine

/-!
Cross the quiet padding and the payload. The 171-site alarm occurs
on an undercount. Otherwise the active prefix stays far enough east
until an alternating strip forms at the cutoff.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
open Pace Pace.Piece
open Restart (Bits)
open Balance (tail blanks)

def Linked (x : Row) (k : Nat) (w : Bits) :=
  ∃ y, Printed y (size w.length) (pieces k w) ∧ ∀ i≥port k w.length, x i=y i

variable {x y : Row} {k t : Nat} {w : Bits} {j : Int}

theorem alarm (m : Nat) (h : Hot y j (blanks m++tail)) : Strip y (j-158) 171 mark := by
  have e : blanks m++tail=tail++blanks m := by
    change List.replicate m middle++List.replicate 3 middle=
      List.replicate 3 middle++List.replicate m middle
    rw [Balance.concat,Balance.concat,Nat.add_comm]
  rw [e] at h
  have g := Balance.strip h.1
  rw [show width tail=234 by decide] at g
  have lower : ∀ i : Fin 158, (Balance.image 0 tail).testBit (76+i.val)=mark.testBit i.val :=
    by decide +kernel
  have upper : ∀ i : Fin 13, Pace.mark.testBit i.val=mark.testBit (158+i.val) :=
    by decide +kernel
  intro i hi
  by_cases b : i<158
  · rw [show j-158+↑i=j-↑(234:Nat)+↑(76+i) by omega,g _ (by omega)]
    exact lower ⟨i,b⟩
  rw [show j-158+↑i=j+↑(i-158) by omega,h.word _ (by omega)]
  have z := upper ⟨i-158,by omega⟩
  dsimp only at z
  rwa [show 158+(i-158)=i by omega] at z

theorem Linked.hit (a : Linked x k w) (h : w.count true<k) :
    detector.fires (run x (arrival w)) := by
  obtain ⟨y,b,c⟩ := a
  rw [covered h] at b
  have g := alarm _ b.hot.travel
  have f := shape w (17*(w.count true+1))
  rw [f.1,f.2.1,show 116*budget w.length+7140*w.length+170*w.count true+
    68*(17*(w.count true+1))=arrival w by unfold arrival;omega,
    show entry (size w.length)-↑(132*budget w.length+8280*w.length+
      78*(17*(w.count true+1)))-158= -170-↑(arrival w) by
      unfold entry top size arrival;omega] at g
  rw [fires]
  intro i hi
  rw [Ruler.same c _ _ (by unfold port time arrival;omega)]
  exact g i hi

theorem slice (p : Printed y (size w.length) (pieces k w)) (h : k≤w.count true)
    (ht : t<time k w.length) :
    ∃ j q rest, Cold (frame y t) j q (rest++tail) ∧
      j-↑(width rest)=port k w.length+158 ∧ 56≤j+↑t ∧
      (q+offset rest)%17=t%17 := by
  have a := shape w (17*k)
  have u : time k w.length≤ticks (line k w) := by unfold line time;omega
  have e := (layout k w).1
  have f : offset (line k w)%17=0 := a.2.2
  change Printed y (size w.length) (line k w++tail) at p
  obtain ⟨j,q,r,c,g,b,z⟩ := p.hot.slice t (by omega)
  unfold port at *
  exact ⟨j,q,r,c,by omega,by omega,by omega⟩

theorem Linked.low (a : Linked x k w) (h : k≤w.count true)
    (ht : t<time k w.length) (i : Nat) (hi : i<13) :
    frame x t (port k w.length+↑i)=lane false t (↑i-2) := by
  obtain ⟨y,b,c⟩ := a
  rw [Ruler.same c _ _ (by omega)]
  have z := Balance.lowBits ⟨t%17,by omega⟩ ⟨i,hi⟩
  dsimp only [body,lane] at z
  rw [Nat.mod_mod,clock_mod] at z
  obtain ⟨j,q,r,v,e,_,f⟩ := slice b h ht
  have g := v.endOf.phase_eq f
  rw [e] at g
  simp only [tail,Cold,phase,Nat.add_zero] at g
  rw [lane,←z]
  split
  · rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)-
      ↑(span middle)+↑(76+i) by change _=port k w.length+158-78-78-78+_;omega]
    exact g.2.2.1 _ (by change 76+i<78;omega)
  rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)+↑(i-2) by
    change _=port k w.length+158-78-78+_;omega]
  exact g.2.1 _ (by change i-2<78;omega)

def clockPair (u : Nat) := clock false u >>> 24

theorem Linked.shield (a : Linked x k w) (h : k≤w.count true) (ht : t<time k w.length) :
    Strip (frame x t) (port k w.length) 2 (clockPair t) := by
  intro i hi
  rw [a.low h ht _ (by omega),lane,clockPair,Nat.testBit_shiftRight,
    show ((↑i-2:Int)%26).toNat=24+i by omega]

theorem Linked.before (a : Linked x k w) (h : k≤w.count true) (ht : t<time k w.length) :
    ¬detector.fires (run x t) := by
  intro f
  have hit := narrow f
  by_cases l : t+12≤time k w.length
  · obtain ⟨y,b,c⟩ := a
    obtain ⟨j,p,r,v,e,u,_⟩ := slice b h ht
    apply v.clear (-12-↑t) (by
      rw [width_append,show width tail=234 by decide]
      unfold port at e;omega) (by omega)
    intro i hi
    rw [←Ruler.same c t _ (by unfold port;omega)]
    exact hit i hi
  let u := time k w.length-t
  have sm : 0<u ∧ u<12 := by unfold u;omega
  apply Balance.close ⟨u,sm.2⟩ sm.1
  intro i hi
  change i.val≤u at hi
  have z := hit (12-i.val) (by omega)
  rw [show (-12:Int)-↑t+↑(12-i.val)=port k w.length+↑(u-i.val) by unfold port u at *;omega,
    a.low h ht _ (by omega)] at z
  have g : t%17=(17-u)%17 := by unfold u time budget at *;omega
  change lane false (17-u) (↑(u-i.val)-2)=Pace.mark.testBit (12-i.val)
  unfold lane clock at z ⊢
  rwa [g] at z

end Rule30.HiddenTile.Curtain

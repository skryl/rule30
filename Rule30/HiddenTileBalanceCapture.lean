import Rule30.HiddenTileBalance

/-!
Below threshold the seam reaches exactly sites −12 through 0 at
an ordinary triple boundary. With at least k ones the same region
stays in the idle carrier up to the lower timing stripe.
-/
namespace Rule30.HiddenTile.Balance
open Ruler (frame)
open Pace Pace.Piece

variable {k t : Nat} {w : List Bool}

def arrival (w : List Bool) := 1224+7140*w.length+1326*w.count true

theorem concat (n m : Nat) :
    List.replicate n middle++List.replicate m middle=List.replicate (n+m) middle := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,ih,show n+1+m=n+m+1 by omega,
      List.replicate_succ]

theorem covered (h : w.count true<k) :
    pieces k w=part w (17*(w.count true+1))++(blanks (17*k-17*(w.count true+1))++tail) := by
  unfold pieces line part blanks
  simp only [List.append_assoc]
  rw [←List.append_assoc
    (List.replicate (17*(w.count true+1)) middle),concat,
    show 17*(w.count true+1)+(17*k-17*(w.count true+1))=17*k by omega]

theorem capture (h : w.count true<k) :
    detector.fires (run (board k w) (arrival w)) := by
  have e := installed k w
  rw [covered h] at e
  have g := e.travel.word
  have l := shape w (17*(w.count true+1))
  rw [l.1,l.2.1,show 68+(7140*w.length+170*w.count true+68*(17*(w.count true+1)))=
    arrival w by unfold arrival;omega,
    show launch k w.length-↑(8280*w.length+78*(17*(w.count true+1)))=
      -12-↑(arrival w) by unfold arrival launch port time;omega] at g
  rw [fires]
  intro i hi
  rw [upper _ _ _ _ (by unfold port time arrival;omega)]
  exact g i hi

theorem slice (h : k≤w.count true) (ht : t<time k w.length) :
    ∃ j p rest, Cold (frame (raw k w) t) j p (rest++tail) ∧
      j-↑(width rest)=port k w.length+158 ∧ 56≤j+↑t ∧
      (p+offset rest)%17=t%17 := by
  have a := shape w (17*k)
  have u : time k w.length≤68+ticks (line k w) := by unfold time line;omega
  have e : launch k w.length-↑(width (line k w))=port k w.length+158 := (layout k w).1
  have f : offset (line k w)%17=0 := a.2.2
  have v : Installed (raw k w) (launch k w.length) (line k w++tail) := installed k w
  obtain ⟨j,p,r,c,g,b,q⟩ := v.slice t (by omega)
  unfold port at *
  exact ⟨j,p,r,c,by omega,by omega,by omega⟩

theorem buffer (h : k≤w.count true) (ht : t<time k w.length) :
    Cold (frame (raw k w) t) (port k w.length+158) t tail := by
  obtain ⟨j,p,r,c,e,_,f⟩ := slice h ht
  rw [←e]
  exact c.endOf.phase_eq f

theorem lowBits : ∀ p : Fin 17, ∀ i : Fin 13,
    (if i.val<2 then (body middle p.val).testBit (76+i.val)
     else (body middle p.val).testBit (i.val-2))=lane false p.val (↑i.val-2) := by
  decide +kernel

theorem lower (h : k≤w.count true) (ht : t<time k w.length) (i : Nat) (hi : i<13) :
    frame (board k w) t (port k w.length+↑i)=lane false t (↑i-2) := by
  rw [upper _ _ _ _ (by omega)]
  have z := lowBits ⟨t%17,by omega⟩ ⟨i,hi⟩
  dsimp only [body,lane] at z
  rw [Nat.mod_mod,clock_mod] at z
  have g := buffer h ht
  simp only [tail,Cold,phase,Nat.add_zero] at g
  rw [lane,←z]
  split
  · rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)-
      ↑(span middle)+↑(76+i) by change _=port k w.length+158-78-78-78+_;omega]
    exact g.2.2.1 _ (by change 76+i<78;omega)
  rw [show port k w.length+↑i=port k w.length+158-↑(span middle)-↑(span middle)+↑(i-2) by
    change _=port k w.length+158-78-78+_;omega]
  exact g.2.1 _ (by change i-2<78;omega)

theorem shield (h : k≤w.count true) (ht : t<time k w.length) :
    Gate.Cold (frame (board k w) t) (port k w.length) t := by
  have g := lower h ht 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at g
  have z := lower h ht 1 (by decide)
  simp only [Int.natCast_one] at z
  rw [Gate.Cold,g,z]
  exact ⟨rfl,rfl⟩

theorem close : ∀ u : Fin 12, 0<u.val →
    ¬∀ i : Fin 13, i.val≤u.val →
      lane false (17-u.val) (↑(u.val-i.val)-2)=mark.testBit (12-i.val) := by
  decide +kernel

theorem before (h : k≤w.count true) (ht : t<time k w.length) :
    ¬detector.fires (run (board k w) t) := by
  rw [fires]
  intro hit
  by_cases l : t+12≤time k w.length
  · obtain ⟨j,p,r,c,e,f,_⟩ := slice h ht
    apply c.clear (-12-↑t) (by
      rw [width_append,show width tail=234 by decide]
      unfold port at e;omega) (by omega)
    intro i hi
    rw [←upper k w t _ (by unfold port;omega)]
    exact hit i hi
  let u := time k w.length-t
  have sm : 0<u ∧ u<12 := by unfold u;omega
  apply close ⟨u,sm.2⟩ sm.1
  intro i hi
  change i.val≤u at hi
  have z := hit (12-i.val) (by omega)
  rw [show (-12:Int)-↑t+↑(12-i.val)=port k w.length+↑(u-i.val) by unfold port u at *;omega,
    lower h ht _ (by omega)] at z
  have g : t%17=(17-u)%17 := by unfold u time at *;omega
  change lane false (17-u) (↑(u-i.val)-2)=mark.testBit (12-i.val)
  unfold lane clock at z ⊢
  rwa [g] at z

end Rule30.HiddenTile.Balance

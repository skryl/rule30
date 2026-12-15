import Rule30.CyclicScan

/-! Use the Balance capture argument and its prechecked idle seam
lemmas at the speed of this bank. A high input anywhere delays the
front by at least 170 ticks beyond the undelayed traversal. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Balance (detector fires)
variable {w : Input} {t : Nat}

theorem positive (h : high w=0) :
    detector.fires (run (board w) (report w.length)) := by
  have x : Installed (raw w) (launch w.length) (runway w++Balance.tail) := installed w
  have v := x.travel.word
  have g := shape w
  rw [show 68+ticks (runway w)=report w.length by unfold report;omega,
    show launch w.length-↑(width (runway w))= -12-↑(report w.length) by
      unfold launch report;omega] at v
  rw [fires]
  intro i hi
  rw [upper _ _ _ (by unfold port report deadline;omega)]
  exact v i hi

theorem early (h : high w=0) (l : t<report w.length) :
    ¬detector.fires (run (board w) t) := by
  rw [fires]
  intro v
  have z : Strip (frame (raw w) t) (-12-↑t) 13 mark := by
    intro i hi
    rw [←upper w t _ (by unfold port report deadline at *;omega)]
    exact v i hi
  have p := installed w
  rw [pieces,runway,List.append_assoc] at p
  have a := bankSize w
  have d : launch w.length-↑(width (tracks w))+↑(68+ticks (tracks w))=158 := by
    unfold launch;omega
  by_cases f : t<68+ticks (tracks w)
  · obtain ⟨j,q,r,c,b,e,_⟩ := p.slice t f
    apply c.clear (-12-↑t) _ _ z
    · rw [width_append,width_append,(Balance.plain _).1];omega
    omega
  let r := t-(68+ticks (tracks w))
  have g := Balance.noMid p.travel (t:=r) (by unfold r report at *;omega)
  rw [←Ruler.add,show 68+ticks (tracks w)+r=t by unfold r;omega,
    show launch w.length-↑(width (tracks w))-10*↑(17:Nat)-↑r= -12-↑t by unfold r;omega] at g
  exact g z

theorem stage (h : 0<high w) (l : t<deadline w.length) :
    ∃ j p rest, Cold (frame (raw w) t) j p (rest++Balance.tail) ∧
      j-↑(width rest)=port w.length+158 ∧ 56≤j+↑t ∧ (p+offset rest)%17=t%17 := by
  have a := shape w
  have u : deadline w.length≤68+ticks (runway w) := by unfold deadline;omega
  have e := (layout w).1
  have v : Installed (raw w) (launch w.length) (runway w++Balance.tail) := installed w
  obtain ⟨j,p,r,c,g,b,q⟩ := v.slice t (by omega)
  unfold port at *
  exact ⟨j,p,r,c,by omega,by omega,by omega⟩

theorem quietTail (h : 0<high w) (l : t<deadline w.length) :
    Cold (frame (raw w) t) (port w.length+158) t Balance.tail := by
  obtain ⟨j,p,r,c,e,_,f⟩ := stage h l
  rw [←e]
  exact c.endOf.phase_eq f

theorem guardBits (h : 0<high w) (l : t<deadline w.length) (i : Nat) (hi : i<13) :
    frame (board w) t (port w.length+↑i)=lane false t (↑i-2) := by
  rw [upper _ _ _ (by omega)]
  have z := Balance.lowBits ⟨t%17,by omega⟩ ⟨i,hi⟩
  dsimp only [body,lane] at z
  rw [Nat.mod_mod,clock_mod] at z
  have g := quietTail h l
  simp only [Balance.tail,Cold,phase,Nat.add_zero] at g
  rw [lane,←z]
  split
  · rw [show port w.length+↑i=port w.length+158-↑(span middle)-↑(span middle)-
      ↑(span middle)+↑(76+i) by change _=port w.length+158-78-78-78+_;omega]
    exact g.2.2.1 _ (by change 76+i<78;omega)
  rw [show port w.length+↑i=port w.length+158-↑(span middle)-↑(span middle)+↑(i-2) by
    change _=port w.length+158-78-78+_;omega]
  exact g.2.1 _ (by change i-2<78;omega)

end Rule30.CyclicScan

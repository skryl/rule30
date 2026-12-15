import Rule30.CompassBellCrestTempoFieldTap

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
open Turn (Present path pathStep)
open Five.Stock (flip)

variable {x : Row} {j : Int} {v : Nat} {c h : Bool}

def Ready (x : Row) (j : Int) (v : Nat) :=
  Strip x (j-9) 9 packet ∧ Strip x j 7 v

theorem Ready.track (a : Ready x j v) (t : Nat) :
    Present x (j-9) t (path (input v) t) := by
  apply pathStep
  rw [Present,Ruler.origin]
  exact Pace.join (l:=9) a.1 a.2 (by decide)

theorem Ready.issue (a : Ready x j v) (r : v<128) (l : v.testBit 0=false) :
    run x 8 (j-1)=false ∧ run x 8 j=Field.issue v := by
  have y := a.track 8
  rw [Present] at y
  obtain ⟨u,g,t⟩ := checkWrite ⟨v,r⟩
  have p := (y 0 (Nat.lt_of_lt_of_le (by decide : 0<2) u)).trans g
  have q := (y 1 u).trans (t l)
  rw [Ruler.frame,show j-9+↑(0:Nat)+↑(8:Nat)=j-1 by omega] at p
  rw [Ruler.frame,show j-9+↑(1:Nat)+↑(8:Nat)=j by omega] at q
  exact ⟨p,q⟩

theorem Ready.flanks (a : Ready x j v) (r : v<128) (l : v%16≠8) :
    run x 7 (j-2)=true ∧ run x 7 j=true := by
  have y := a.track 7
  rw [Present] at y
  obtain ⟨u,g,t⟩ := checkPulse ⟨v,r⟩
  have p := (y 0 (Nat.lt_of_lt_of_le (by decide : 0<3) t)).trans u
  have q := (y 2 t).trans (g l)
  rw [Ruler.frame,show j-9+↑(0:Nat)+↑(7:Nat)=j-2 by omega] at p
  rw [Ruler.frame,show j-9+↑(2:Nat)+↑(7:Nat)=j by omega] at q
  exact ⟨p,q⟩

theorem Ready.update (a : Ready x j v) (r : v<128) :
    ∃k<128,Strip (run x 8) (j-1) 7 (output v k) := by
  obtain ⟨k,l,w⟩ := Restart.packed x (j+7) 7
  refine ⟨k,l,?_⟩
  have f : Strip x (j+7-↑(7:Nat)) 7 v := by rw [show j+7-↑(7:Nat)=j by omega];exact a.2
  have b := Pace.join f w r
  rw [show j+7-↑(7:Nat)=j by omega] at b
  have u := Pace.join (l:=9) a.1 b (by decide)
  have z (t : Nat) : Strip (Ruler.frame x t) (j-9) (23-2*t)
      (Pace.roll (2^9*(2^7*k+v)+packet) t) := by
    induction t with
    | zero => rw [Ruler.origin];exact u
    | succ t ih =>
      rw [show 23-2*(t+1)=23-2*t-2 by omega]
      exact ih.next
  have g := (z 8).trim (m:=7) (q:=output v k) (by decide) rfl
  intro i hi
  have e := g i hi
  rwa [Ruler.frame,show j-9+↑i+↑(8:Nat)=j-1+↑i by omega] at e

theorem Ready.next (a : Ready x j (port c h)) :
    ∃v<128,Strip (run x 8) (j-1) 7 v ∧ final c h v := by
  obtain ⟨k,l,w⟩ := a.update (safe ..).1
  exact ⟨_,Nat.mod_lt _ (by decide : 0<128),w,middle c h ⟨k,l⟩⟩

theorem Ready.control (a : Ready x j (port c h)) :
    x (j+6)=(!h) ∧ run x 8 j=(!(c && h)) ∧ run x 7 (j-1)=(c && h) ∧
      step (flip (run x 7) (j-1))=flip (run x 8) j := by
  obtain ⟨v,_,z,q⟩ := a.next
  have u := (a.2 6 (by decide)).trans (safe c h).2.2.2.2
  have b := (z 1 (by decide)).trans q.2.1
  rw [show j-1+↑(1:Nat)=j by omega] at b
  have e := a.flanks (safe ..).1 (safe ..).2.1
  refine ⟨u,b,?_,isolated e.1 e.2⟩
  rw [show run x 8=step (run x 7) by rfl,step,e.2,localRule] at b
  simpa using b

theorem toggles (a : Strip x j 7 (port c h)) :
    Strip (flip x (j+1)) j 7 (port (!c) h) ∧
    Strip (flip x (j+6)) j 7 (port c (!h)) := by
  rw [(safe c h).2.2.1,(safe c h).2.2.2.1]
  exact ⟨change a 1,change a 6⟩

theorem toggleLast (a : Strip x j 7 v) (r : v<128) (l : final c h v) :
    ∃u<128,Strip (flip x (j+1)) j 7 u ∧ u.testBit 0=false ∧ issue u=true := by
  have e : ∀w : Fin 128,(w.val ^^^ 2)<128 ∧ (w.val ^^^ 2).testBit 0=w.val.testBit 0 :=
    by decide +kernel
  obtain ⟨f,g⟩ := e ⟨v,r⟩
  exact ⟨_,f,change a 1,g.trans l.1,l.2.2.2⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap

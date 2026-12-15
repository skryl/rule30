import Rule30.CompassBellApertureSevenSoundPortLimit

/-! Every permitted first date occurs with a finite eastern word.
A single construction provides whole compatible finite histories
of arbitrarily many earlier cycles. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Compare (origin intact)
open Canal (Lower)

def due (k : Nat) := 25+13*k
def Depth (x : Row) (k : Nat) := Armed x ∧ First x (24+13*k)
def elapsed (m k : Nat) := 13*(4+129*m-k)
def earlier (m k : Nat) := run (start m) (elapsed m k)
def clip (x : Row) (k : Nat) : Row := fun i => if i≤↑(due k) then x i else false
def atDate (k : Nat) := clip (earlier ((k+124)/129) k) k

variable {x y : Row} {m n j k : Nat}

theorem Depth.departure (h : Depth x k) : Break x (due k) := by
  rw [show due k=24+13*k+1 by unfold due;omega]
  exact failure h.1.1 h.2 (by omega) (by omega)

theorem Depth.decision (h : Depth x k) : Clear x k ∧ sample x k=false := by
  apply necessary h.1
  rw [show test k+8=due k by unfold test due;omega]
  exact h.departure

theorem Depth.retain (h : Depth x k) (a : West x y (due k)) : Depth y k := by
  have g (i : Nat) (l : i≤24+13*k) :
      Watched.alarm.fires (run x i) ↔ Watched.alarm.fires (run y i) := by
    rw [alarm_iff,alarm_iff,(a.move i) _ (by unfold due;omega),(a.move i) _ (by unfold due;omega)]
  have f : First y (24+13*k) :=
    ⟨(g _ (by omega)).mp h.2.1,fun _ l => mt (g _ (by omega)).mpr (h.2.2 _ l)⟩
  exact ⟨⟨(a.trim (by omega)).copy h.1.1,fun i l => f.2 i (by omega)⟩,f⟩

theorem Depth.cut (h : Depth x k) : Depth (clip x k) k ∧ Blank (clip x k) (due k) :=
  ⟨h.retain (fun _ l => (if_pos l).symm),fun i l => if_neg (by omega)⟩

theorem history (l : k≤4+129*m) : Depth (earlier m k) k := by
  obtain ⟨a,h,_⟩ := report (admits m)
  have u : Quiet (start m) (elapsed m k) := fun i e =>
    h.2 i (by unfold elapsed at e;omega)
  have b : Lower (earlier m k) 0 0 :=
    (u.lower a.1).phase (by unfold elapsed;omega)
  have c : First (earlier m k) (24+13*k) := by
    refine ⟨?_,?_⟩
    · rw [earlier,←run_add,show elapsed m k+(24+13*k)=76+1677*m by unfold elapsed;omega]
      exact h.1
    intro i e
    rw [earlier,←run_add];exact h.2 _ (by unfold elapsed;omega)
  exact ⟨⟨b,fun i z => c.2 i (by omega)⟩,c⟩

theorem link (l : k+1≤4+129*m) : run (earlier m (k+1)) 13=earlier m k := by
  rw [earlier,earlier,←run_add,show elapsed m (k+1)+13=elapsed m k by unfold elapsed;omega]

theorem upstream (l : 4+129*j≤k) (p : k≤4+129*m) :
    Lower (earlier m k) (origin j) 0 := by
  obtain ⟨a,b⟩ := originate (admits m)
  have z := (Canal.deliver a b (13*(m-j))).1
  rw [show origin m-41*↑(13*(m-j):Nat)=origin j by unfold origin;omega] at z
  have h : Lower (start m) (origin j) 0 :=
    (((unchanged m).trans ((admits m).trim (by omega))).trim (by unfold origin;omega)).copy (intact j)
  have g (t : Nat) (e : t≤76+129*(13*(m-j))) : Lower (run (start m) t) (origin j) t := by
    induction t with
    | zero => exact h
    | succ t ih => exact (ih (by omega)).next (z.2 t (by omega))
  exact (g _ (by unfold elapsed;omega : elapsed m k≤_)).phase (by unfold elapsed;omega)

theorem passing (l : j≤m) :
    Canal.Pulse (run (earlier m (4+129*j)) 76) (origin j) := by
  rw [earlier,←run_add,show elapsed m (4+129*j)+76=76+1677*(m-j) by unfold elapsed;omega]
  exact through (admits m) l

theorem unlimited (k : Nat) :
    Blank (atDate k) (due k) ∧ Armed (atDate k) ∧ Clear (atDate k) k ∧
      sample (atDate k) k=false ∧ Break (atDate k) (25+13*k) := by
  obtain ⟨a,b⟩ := (history (m:=(k+124)/129) (k:=k) (by omega)).cut
  exact ⟨b,a.1,a.decision.1,a.decision.2,a.departure⟩

theorem advance (l : 4+129*j≤k) : West Canal.Compare.base (atDate k) (origin j) := by
  intro i u
  obtain ⟨n,rfl⟩ : ∃n : Nat,i=origin j-↑n := ⟨(origin j-i).toNat,by omega⟩
  rw [atDate,clip,if_pos (by unfold origin due;omega),intact,upstream l (by omega)]

end Rule30.Watched.Control.Seven.Edge.Sound.Port

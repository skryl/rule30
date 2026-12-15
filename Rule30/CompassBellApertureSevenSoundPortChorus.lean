import Rule30.CompassBellApertureSevenSoundPortChorusGhost

/-!
At authentic nonempty launches a guarded break implies an earlier
source mark. A mark yields unboundedly many later contacts. This
equivalence needs the route. Dropping it permits the off-route
reports in PortChorusGhost.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus

variable (p : Plan.Target) (w : Word) {c : Clock} {i n : Nat}

def Marked := Halts CTS.next p.marked (CTS.initial p.prog w)

theorem source (g : c.Loaded (Siren.target p).prog)
    (a : c.E=Queue.launch 0 (Siren.encode w)) (l : Local c i)
    (h : Heard c (shape (Siren.target p).prog) i n) :
    ∃ j,4*j<12*i ∧ p.marked (Siren.after (CTS.initial p.prog w) j) := by
  obtain ⟨v,z⟩ := h.1.read g a l h.2
  exact prior p w i v z

theorem real (g : c.Loaded (Siren.target p).prog)
    (a : c.E=Queue.launch 0 (Siren.encode w)) (l : Local c i)
    {v : Word} (d : queue p w (command i)=target++v) :
    ∃ n≥command i,Heard c (shape (Siren.target p).prog) i n ∧
      c.E+n=Queue.launch (address i) (target++v) := by
  have u := ticket (genuine p w (t:=command i) (by rw [d];exact List.cons_ne_nil _ _)) g a
  have t := u.age g a
  have y : (Path.state (Siren.target p).prog (Siren.encode w) (command i)).tape=target++v := d
  exact ⟨_,t.1,delivery u g a l y,t.2.1.trans (congrArg _ y)⟩

def receiver := infinite (Siren.target p).prog (Siren.encode w)

theorem commandReports : Marked p w ↔
    ∃i n, Heard (receiver p w) (shape (Siren.target p).prog) i n := by
  constructor
  · intro h
    obtain ⟨i,_,v,d⟩ := recurring p w h 0
    obtain ⟨n,_,r,_⟩ := real p w (fullLoaded _ _) rfl (unlimited _ _ i) d
    exact ⟨i,n,r⟩
  rintro ⟨i,n,r⟩
  obtain ⟨j,_,z⟩ := source p w (fullLoaded _ _) rfl (unlimited _ _ i) r
  exact ⟨j,z⟩

theorem periodicPrefix : Marked p w ↔
    ∀b,∃ i≥b,∃ n≥command i,
      Heard (clock (Siren.target p).prog i (Siren.encode w)) (shape (Siren.target p).prog) i n := by
  constructor
  · intro h b
    obtain ⟨i,l,v,d⟩ := recurring p w h b
    obtain ⟨n,z,r,_⟩ := real p w (loaded _ i _) rfl (installed _ _ _ (Nat.le_refl _)) d
    exact ⟨i,l,n,z,r⟩
  intro h
  obtain ⟨i,_,n,_,r⟩ := h 0
  obtain ⟨j,_,z⟩ := source p w (loaded _ i _) rfl (installed _ _ _ (Nat.le_refl _)) r
  exact ⟨j,z⟩

/-- Each of these late real contacts is preceded by an equally
convincing panel on the same moving ray. No raw path reaches it. -/
theorem paired (h : Marked p w) (b : Nat) :
    let c := receiver p w
    let s := shape (Siren.target p).prog
    ∃ i≥b,∃ m>b,∃ n>m,
      (∀j, ¬Route c s j m) ∧ Report (run c.x (c.P*m)) (spot c i m) ∧
      Heard c s i n ∧ (∀z≥pivot c i-29,c.row m z=c.row n z) ∧
      (∀r≤c.P*n,¬Report (run (edited c i r) (c.P*n-r)) (spot c i n)) := by
  let c := receiver p w
  obtain ⟨i,l,v,d⟩ := recurring p w h (c.E+b)
  have u : Local c i := unlimited _ _ _
  have g : c.Loaded (Siren.target p).prog := fullLoaded _ _
  obtain ⟨n,_,r,a⟩ := real p w g rfl u d
  have b' := late c.E b l
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show c.E≤fake i by omega)
  have y := copy e.symm a
  exact ⟨i,by omega,m,by omega,n,y.1,offRoute g rfl (wrongLength p w i) e.symm,
    (ghost u e.symm).2,r,y.2,fun _ t=>earlier t (necessary r.2)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus

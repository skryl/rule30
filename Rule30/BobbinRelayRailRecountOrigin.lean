import Rule30.BobbinRelayRailRecountCycle

/-!
Only one initial site selects the starting count. Rule 30 writes
the control to site -5 at tick one. In a diagnostic copy, just that
generated site may be assigned a replacement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle
open RingScan Carry Shadow.Control
set_option Elab.async false

def initial (m : Nat) (y : Bool) :=
  Rec.concat (Counter.header y) 27 (scan (Recount.feed (script m) 0))
def changed (m : Nat) (y v : Bool) := replace (push (initial m y)) 6 v
def source (m : Nat) (y : Bool) := row (initial m y)
def trial (m : Nat) (y v : Bool) := Rec.trial (source m y) 1 (-5) v

theorem scanPeriod {x : Tape} (h : Rec.Ultimately x) : Rec.Ultimately (scan x) := by
  obtain ⟨b,p,hp,g⟩ := h
  by_cases e : Equal x (fun _ => true)
  · obtain ⟨d,t⟩ := e
    have r : Repeats x d 3 := fun i hi => (t _ (by omega)).trans (t _ hi).symm
    refine ⟨d,3,by decide,r.lock (Nat.le_refl _) ?_⟩
    rw [state,state,state,t _ (by omega),t _ (by omega),t _ (by omega)]
    cases state x d <;> rfl
  exact ⟨_,2*p,by omega,g.double hp e⟩

theorem common (m : Nat) : ∃ b p,0<p ∧ ∀ y, Repeats (initial m y) b p := by
  obtain ⟨d,p,h,r⟩ := scanPeriod (ultimate (f:=script m) (j:=0) (k:=period m)
    (by unfold period;omega) (fun i => by simp [script]))
  exact ⟨27+d,p,h,fun _ => joinRepeats r _ _⟩

theorem inputSite (m : Nat) (i : Int) : source m false i≠source m true i ↔ i= -4 := by
  have a (j : Nat) : initial m false j≠initial m true j ↔ j=4 := by
    by_cases h : j<27
    · have e := Counter.literal j
      simpa only [Counter.initial,initial,Rec.concat,if_pos h] using e
    simp [initial,Rec.concat,h,show j≠4 by omega]
  by_cases h : i>0
  · simp [source,row,h,show i≠ -4 by omega]
  rw [source,source,row,row,if_neg h,if_neg h,a];omega

theorem write (m : Nat) (y : Bool) :
    source m y (-4)=y ∧ source m y (-5)=false ∧ run (source m y) 1 (-5)=y := by
  have h := congrFun (run_eq (initial m y) 1) 6
  have e : initial m y 4=y ∧ initial m y 5=false ∧ push (initial m y) 6=y := by
    cases y <;> exact ⟨rfl,rfl,rfl⟩
  exact ⟨e.1,e.2.1,h.trans e.2.2⟩

theorem only (m : Nat) (y v : Bool) (i : Int) :
    trial m y v i≠run (source m y) 1 i ↔ i= -5 ∧ v≠y := by
  by_cases h : i= -5
  · subst i;simp [trial,Rec.trial,(write m y).2.2]
  simp [trial,Rec.trial,h]

theorem unedited (m : Nat) (y : Bool) : trial m y y=run (source m y) 1 := by
  funext i;exact Decidable.byContradiction (fun h => (only _ _ _ _ |>.mp h).2 rfl)

theorem boot (m : Nat) (y v : Bool) :
    Ready (changed m y v) 27 (Counter.count v) (Recount.feed (script m) 0) := by
  have a : initial m y 25=false := by cases y <;> rfl
  have b : initial m y 26=false := by cases y <;> rfl
  have e : drop (changed m y v) 27=drop (push (initial m y)) 27 := by
    funext i;exact if_neg (by omega : 27+i≠6)
  have t (i : Nat) (l : i<27) : changed m y v i=Counter.changed y v i := by
    have q : push (initial m y) i=push (Counter.initial y) i :=
      through (n:=27) (fun _ h => (if_pos h).trans (if_pos h).symm) 1 i l
    rw [changed,Counter.changed,replace,replace,q]
  constructor
  · have r := (Counter.boot y v).profile
    rw [Holds,Profile.launch (n:=27) (x:=Counter.changed y v)
      (y:=Counter.changed y v) (fun _ _ => rfl)] at r
    exact (Profile.launch t _).trans r
  rw [e,show 27=25+2 by decide,clean _ _ a b,initial,Rec.tail,invert]

theorem observeAt (m : Nat) (y v : Bool) (d k i : Nat) (h : k≤d) (l : i<d) :
    run (trial m y v) (date d k) (↑(1+date d k : Nat)-↑i)=passes (changed m y v) k i := by
  have e := Rec.placed (initial m y) 6 1 v (1+date d k) i (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq (initial m y) 1] at e
  exact e.symm.trans (observe _ _ _ _ h l)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle

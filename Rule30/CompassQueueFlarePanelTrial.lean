import Rule30.CompassQueueFlarePanelMount

/-! For every tape and every live phase-one trial, one contiguous
word ends in the raw control bit. Inverting that one physical bit
in a separate copy has an exact effect on both alarms. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target atStep)
open Queue.Flare.Cut (panel PulseAt)
open Relay (Before earlier Contact listen waiting FirstMark)

def clock (j : Nat) := 286*(j/3)+24*(j%3)
def tickAt (k : Nat) := 24+286*k
def view (w : Word) (j : Nat) := run (code.row w) (clock j)
def seen (x : Row) (t : Nat) :=
  panel.fires (run x t) ∧ ∀ j<t, ¬panel.fires (run x j)

theorem cycle (j : Nat) : clock j+24≤clock (j+1) ∧ clock (j+1)≤clock j+238 := by
  unfold clock;omega

theorem schedule (k : Nat) : clock (3*k+1)=tickAt k := by unfold clock tickAt;omega
theorem atPin (k : Nat) : tickAt k=listen k+2 := by unfold tickAt listen;omega

variable {w : Word} {j k : Nat}

theorem quiet (h : Before w j) (t : Nat) (l : t<clock j+16) :
    ¬lit (run (board w) t) := by
  rcases Ribbon.all w with ⟨_,e⟩|⟨i,m,f⟩
  · exact fun q => silent e ⟨_,q⟩
  have a := earlier h m
  exact (fired f).2 _ (by unfold clock at l;omega)

theorem noEarlier (h : Before w j) (t : Nat) (l : t<clock j) :
    ¬panel.fires (run (code.row w) t) := by
  rw [encoded]
  exact Cut.before (ready _) _ (fun s d => quiet h _ (by omega))

theorem signal (h : Before w (3*k+1)) :
    let x := run (code.row w) (listen k)
    Contact x (x 12) ∧ (x 12=false ↔ target.marked (atStep w (3*k+1))) ∧
    (target.marked (atStep w (3*k+1)) → PulseAt x 9 false) := by
  rw [encoded]
  dsimp only
  rcases Ribbon.all w with ⟨d,e⟩|⟨i,m,f⟩
  · have a := (waiting (ready w) k (fun t _ q => silent e ⟨t,q⟩)).2
    rw [a.raw]
    exact ⟨a,iff_of_false (by decide) (d _),fun v => False.elim (d _ v)⟩
  have u := earlier h m
  by_cases p : k=i
  · subst i
    have a := Cut.contact (sent f)
    rw [a.raw]
    exact ⟨a,iff_of_true rfl m.2,fun _ => sent f⟩
  have a := (waiting (ready w) k
    (fun t l => (fired f).2 t (by unfold listen at l;omega))).2
  rw [a.raw]
  have z := (m.1 (3*k+1) (by omega)).2
  exact ⟨a,iff_of_false (by decide) z,fun v => False.elim (z v)⟩

theorem readAt (h : Before w (3*k+1)) :
    let y := view w (3*k+1)
    run (code.row w) (tickAt k-1) 10=false ∧
    y 7=true ∧ y 8=true ∧ y 9=false ∧
    (atStep w (3*k+1)).tape.head?.getD false= !y 10 ∧
    (panel.fires y ↔ target.marked (atStep w (3*k+1))) := by
  obtain ⟨a,c,_⟩ := signal h
  have u := Cut.panelContact a
  dsimp only [view]
  rw [schedule,atPin,Nat.add_sub_assoc (by decide),run_add,run_add]
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_,?_⟩
  · have q := (Ribbon.checked h).2.2
    have g : ∀ a b : Bool,(a=false ↔ b=false) → a=b := by decide
    rw [Ribbon.head h,u.2.2.2.2,g _ _ (q.trans c.symm)]
  rw [Cut.fires,and_iff_right u.2.1,and_iff_right u.2.2.1,and_iff_right u.2.2.2.1,u.2.2.2.2,c]

theorem edited (h : Before w (3*k+1)) :
    let y := Copy.flip (view w (3*k+1)) 10
    (target.marked (atStep w (3*k+1)) → ¬panel.eventually y ∧ ¬rings y) ∧
    (¬target.marked (atStep w (3*k+1)) → panel.fires y ∧ first y 16) := by
  obtain ⟨a,c,p⟩ := signal h
  dsimp only [view]
  rw [schedule,atPin,run_add]
  constructor
  · exact fun m => ⟨Cut.veto (p m),Cut.silenced (p m)⟩
  intro m
  have r : run (code.row w) (listen k) 12=true := by rw [←Bool.not_eq_false];exact mt c.mp m
  have g := (Cut.toggled a).mpr r
  rw [r] at a
  exact ⟨g,Cut.forced a false⟩

theorem hit (m : FirstMark w (3*k+1)) :
    seen (code.row w) (tickAt k) ∧ first (code.row w) (tickAt k+16) ∧
    let y := Copy.flip (run (code.row w) (tickAt k)) 10
    ¬panel.eventually y ∧ ¬rings y := by
  have h : Before w (3*k+1) := fun i l => (m.1 _ l).2
  have g := (readAt h).2.2.2.2.2.mpr m.2
  have e := noEarlier h
  have u := (edited h).1 m.2
  rw [view,schedule] at g u
  rw [schedule] at e
  refine ⟨⟨g,e⟩,?_,u⟩
  have v := quiet h
  rw [schedule] at v
  refine ⟨?_,by rw [encoded];exact v⟩
  rw [atPin,show listen k+2+16=listen k+18 by omega,run_add]
  exact (Cut.contact ((signal h).2.2 m.2)).lit.1

theorem miss (h : Before w (3*k+1)) (n : ¬target.marked (atStep w (3*k+1))) :
    (∀ t≤tickAt k, ¬panel.fires (run (code.row w) t)) ∧
    (∀ t≤tickAt k+16, ¬lit (run (code.row w) t)) ∧
    let y := Copy.flip (run (code.row w) (tickAt k)) 10
    panel.fires y ∧ first y 16 := by
  have v := (cycle (3*k+1)).1
  rw [schedule] at v
  have u := (edited h).2 n
  rw [view,schedule] at u
  exact ⟨fun t l => noEarlier (h.next n) _ (by omega),
    fun t l => by rw [encoded];exact quiet (h.next n) _ (by omega),u⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel

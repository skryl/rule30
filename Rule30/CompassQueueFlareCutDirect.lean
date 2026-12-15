import Rule30.CompassQueueFlareCutFixed
import Rule30.CompassQueueFlareCutPanel

/-! One fixed contiguous test. It is present on exactly the
marked command row while the relation is live, and absent at
every ordinary tick before that row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
open Bell.Crest.Scan.Relay
open Pulse (Word)
open Flare.Relay (atStep target Active program oneMore)

def clock (j : Nat) := 572*(j/3)+24*(j%3)
def view (w : Word) (j : Nat) := run (install.row w) (clock j)

variable {w : Word} {j k : Nat}

theorem cycle (j : Nat) : clock j+24≤clock (j+1) ∧ clock (j+1)≤clock j+524 := by
  unfold clock;omega

theorem schedule (k : Nat) : clock (3*k+1)=testAt k := by unfold clock testAt;omega

theorem paths (f : Form w) :
    ((∀ i,Active (atStep w i)) ∧ ¬rings (install.row w)) ∨
    ∃ k,FirstMark w (3*k+1) ∧ first (install.row w) (deadline k) := by
  rcases paired f with a|⟨k,p,q⟩
  · left
    refine ⟨fun i => (a i).1,?_⟩
    rintro ⟨t,y⟩
    obtain ⟨i,v⟩ := (intrinsic f).mp ⟨t,(literal _).mpr y⟩
    exact (a i).1.2 v
  right
  refine ⟨k,p,?_⟩
  rw [identity]
  obtain ⟨b,v,c,e⟩ := form f
  rw [e] at q ⊢
  apply (Bell.Crest.Scan.Relay.exact _ _ _ _).mpr
  exact ⟨_,q,by unfold deadline alarmTime;omega⟩

theorem quiet (f : Form w) (h : Before w j) (t : Nat) (l : t<clock j+16) :
    ¬lit (run (install.row w) t) := by
  rcases paths f with ⟨_,a⟩|⟨k,p,q⟩
  · exact fun y => a ⟨_,y⟩
  have g := earlier h p
  exact q.2 _ (by unfold clock at l;unfold deadline;omega)

theorem armed (w : Word) : Armed (install.row w) (site 0) := by
  rw [identity,Bell.Crest.Scan.Relay.encoded]
  exact Bell.Crest.Scan.Relay.ready _

theorem noEarlier (f : Form w) (h : Before w j) (t : Nat) (l : t<clock j) :
    ¬panel.fires (run (install.row w) t) :=
  before (armed _) _ (fun s d => quiet f h _ (by omega))

theorem emptyPanel : ¬panel.eventually (install.row []) := by
  rintro ⟨t,y⟩
  exact before (armed []) t (fun s _ q => empty ⟨s,(literal _).mpr q⟩) y

theorem signal (f : Form w) (h : Before w (3*k+1)) :
    let x := run (install.row w) (time (3*k+1))
    Contact x (x 12) ∧ (x 12=false ↔ target.marked (atStep w (3*k+1))) ∧
    (target.marked (atStep w (3*k+1)) → PulseAt x 9 false) := by
  have v := prior f h
  rw [alignment] at v
  have a := Bell.Crest.Scan.Relay.checked (form f) v
  rw [identity,time,alignment,strobe]
  refine ⟨a.2.1,a.2.2.trans (marked f h),?_⟩
  intro m
  have z := positive (form f) v ((marked f h).mpr m)
  rw [decide_eq_false (show (2*k)%2≠1 by omega)] at z
  exact z

theorem readAt (f : Form w) (h : Before w (3*k+1)) :
    let y := view w (3*k+1)
    run (install.row w) (testAt k-1) 10=false ∧
    y 7=true ∧ y 8=true ∧ y 9=false ∧
    (atStep w (3*k+1)).tape.head?=some (!y 10) ∧
    (panel.fires y ↔ target.marked (atStep w (3*k+1))) := by
  obtain ⟨a,c,_⟩ := signal f h
  have u := panelContact a
  dsimp only [view]
  rw [schedule,←trialTime,Nat.add_sub_assoc (by decide),run_add,run_add]
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_,?_⟩
  · have e := (fixed f h).value
    rw [Bool.xor_false] at e
    exact e
  rw [fires,and_iff_right u.2.1,and_iff_right u.2.2.1,and_iff_right u.2.2.2.1,u.2.2.2.2,c]

theorem edited (f : Form w) (h : Before w (3*k+1)) :
    let y := Copy.flip (view w (3*k+1)) 10
    (target.marked (atStep w (3*k+1)) → ¬panel.eventually y ∧ ¬rings y) ∧
    (¬target.marked (atStep w (3*k+1)) → panel.fires y ∧ first y 16) := by
  obtain ⟨a,c,p⟩ := signal f h
  dsimp only [view]
  rw [schedule,←trialTime,run_add]
  constructor
  · exact fun m => ⟨veto (p m),(fixed f h).success m⟩
  intro m
  exact ⟨(toggled a).mpr (by rw [←Bool.not_eq_false];exact mt c.mp m),
    ((fixed f h).miss m).2⟩

def direct : Simulation (@CTS.next program) target.marked panel where
  Rel s x := ∃ w j, Form w ∧ Before w j ∧ s=atStep w j ∧ x=view w j
  finish := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d : j%3=1 := by
      rw [←Bell.Crest.Scan.Relay.phaseAt f h];exact congrArg Fin.val m.1
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    exact ⟨0,(readAt f h).2.2.2.2.2.mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d := (cycle j).1
    refine ⟨clock (j+1)-clock j,by omega,⟨w,j+1,f,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [view,←run_add]
    exact noEarlier f (h.next m) _ (by omega)

theorem start (f : Form w) : direct.Rel (CTS.initial program w) (install.row w) :=
  ⟨w,0,f,fun _ l => by omega,rfl,rfl⟩

theorem allTicks (f : Form w) :
    panel.eventually (install.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (direct.correct (start f)).symm

theorem immediate {s : CTS.Config program} {x : Row} (a : direct.Rel s x) :
    panel.fires x ↔ target.marked s := by
  obtain ⟨w,j,f,h,rfl,rfl⟩ := a
  by_cases m : target.marked (atStep w j)
  · have d : j%3=1 := by
      rw [←Bell.Crest.Scan.Relay.phaseAt f h];exact congrArg Fin.val m.1
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    exact (readAt f h).2.2.2.2.2
  have v := (cycle j).1
  exact iff_of_false (noEarlier f (h.next m) _ (by omega)) m

theorem unique {s r : CTS.Config program} {x : Row}
    (a : direct.Rel s x) (b : direct.Rel r x) : s=r := by
  obtain ⟨w,t,e,h,rfl,u⟩ := a
  obtain ⟨v,i,f,g,rfl,p⟩ := b
  have valid {z : Word} {l : Nat} (d : Form z) (q : Before z l) :
      Live (stretch z) (clock l) := by
    refine ⟨form d,fun j w => ?_⟩
    have r := quiet d q j (by omega)
    rwa [identity,Bell.Crest.Scan.Relay.encoded] at r
  rw [view,identity,Bell.Crest.Scan.Relay.encoded] at u p
  obtain ⟨q,z⟩ := uniqueRow (valid e h) (valid f g) (u.symm.trans p)
  have l := injective e f q
  have m : t=i := by unfold clock at z;omega
  rw [l,m]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double

import Rule30.DrumEastLampFilter

/-! Finite control programs and finite support for the fixed detector.
The terminal state uses the identity order independently of later masks. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Stream.Reader (view Near nearMarker)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem eventStop (p : Program) (n i : Nat) (l : i<n) (q : Pair) :
    event (stop p n) i q ↔ event p i q := by
  rw [event,event,Mealy.visible,Mealy.visible,show stop p n i=p i by rw [stop,if_pos l],
    Mealy.priorStop p n i (by omega)]

theorem stopped (p : Program) (a b : Bool) (tail : Row) (n t : Nat) :
    test (view (row (stop p n) a b tail) t)=true ↔
      t<7247+8580*n ∧ test (view (row p a b tail) t)=true := by
  rw [testIff,testIff]
  constructor
  · rintro ⟨i,rfl,e⟩
    have l : i<n := by
      by_cases v : i<n
      · exact v
      simp [event,Mealy.visible,Mealy.showing,show stop p n i=(12,false) by rw [stop,if_neg v]] at e
    rw [eventStop _ _ _ l,stopState _ _ _ _ _ (by omega)] at e
    exact ⟨by omega,i,rfl,e⟩
  rintro ⟨u,i,rfl,e⟩
  refine ⟨i,rfl,?_⟩
  rw [eventStop _ _ _ (by omega),stopState _ _ _ _ _ (by omega)]
  exact e

def cap (ms : Masks) (n : Nat) : Masks := fun i => if i<n then ms i else 0

def finite (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (program (cap ms n) fs s) (index n)) a b (fun _ => false)

def patch (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -148581-137940*(n:Int)≤i then finite ms fs s a b n i else false

variable (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat)

theorem backgrounds :
    eventuallyRepeats (finite ms fs s a b n) ∧ ∀i,698≤i → finite ms fs s a b n i=false :=
  ⟨periodic ..,fun i hi => eastern _ _ _ (fun _ => false) i hi⟩

theorem support (i : Int) (h : i< -148581-137940*(n:Int) ∨ 698≤i) :
    patch ms fs s a b n i=false := by
  rw [patch]
  split
  · exact (backgrounds ms fs s a b n).2 i (by omega)
  rfl

theorem finiteLiteral (j : Nat) (l : j<n) :
    let x := -161026-137940*(j:Int)
    finite ms fs s a b n x=s j ∧ patch ms fs s a b n x=s j := by
  have e : stop (program (cap ms n) fs s) (index n) (index j+1)=(32,s j) := by
    rw [stop,if_pos (by unfold index;omega),parity]
  have v := Branch.literal (stop (program (cap ms n) fs s) (index n)) a b (fun _ => false)
    (index j+1) (by rw [e];dsimp;decide)
  rw [e] at v
  dsimp only
  rw [patch,if_pos (by omega)]
  have q : finite ms fs s a b n (-161026-137940*(j:Int))=s j :=
    Eq.trans (congrArg _ (by unfold index;omega)) v
  exact ⟨q,q⟩

theorem finiteHits (t : Nat) :
    test (view (finite ms fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ Gate.result (ms j) (runState fs s a b j).1
        (runState fs s a b j).2=true := by
  rw [finite,stopped,hits]
  constructor
  · rintro ⟨q,i,e,h⟩
    have l : i<n := by unfold tick at e;unfold index at q;omega
    rw [cap,if_pos l] at h
    exact ⟨i,l,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold tick at e;unfold index;omega,i,e,by rw [cap,if_pos l];exact h⟩

theorem localTest {x y : Row} (l : Near x y) : test x=test y := by
  have m : observes x=observes y := by
    apply Bool.eq_iff_iff.mpr
    rw [observed,observed]
    constructor
    · intro g i h
      rw [g i h,l _ (by omega) (by omega)]
    intro g i h
    rw [g i h,l _ (by omega) (by omega)]
  have z := Branch.localTest l (fun q => three q.1 q.2)
  dsimp only [Branch.test] at z
  rw [test,test,Mealy.stamp,Mealy.stamp,nearMarker l,z,m,l 46 (by decide) (by decide),
    l 86 (by decide) (by decide),l 76 (by decide) (by decide)]

theorem patchHits (t : Nat) (l : t≤101627+94380*n) :
    test (view (patch ms fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ Gate.result (ms j) (runState fs s a b j).1
        (runState fs s a b j).2=true := by
  have u : Near (view (patch ms fs s a b n) t) (view (finite ms fs s a b n) t) := by
    intro i lo _
    apply light_cone
    intro k h _
    rw [patch,if_pos (by unfold Stream.Reader.path at h;omega)]
  rw [localTest u,finiteHits]

end Rule30.DrumEast.Lamp.Branch.Filter

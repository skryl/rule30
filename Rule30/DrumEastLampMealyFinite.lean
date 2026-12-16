import Rule30.DrumEastLampMealy

/-! Finite words for both detectors. Blank both sides for a bounded
horizon, or keep an eventually periodic west for all time. -/
namespace Rule30.DrumEast.Lamp.Branch.Mealy
open Stream.Reader (view Near nearMarker)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

theorem priorStop (p : Program) (n i : Nat) (h : i≤n) :
    prior (stop p n) i=prior p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prior,prior,ih (by omega),show stop p n i=p i by rw [stop,if_pos (by omega)]]

theorem testIff (p : Program) (a b : Bool) (tail : Row) (t : Nat)
    (accept : Bool → Pair → Bool) :
    test accept (view (row p a b tail) t)=true ↔
      ∃i,t=7247+8580*i ∧ visible p i ∧
        accept (xor (p i).2 (Stream.sign (prior p i))) (state p a b i)=true := by
  rw [test,Bool.and_eq_true,classified]
  constructor
  · rintro ⟨⟨i,rfl,e⟩,h⟩
    obtain ⟨_,d,_,x,y⟩ := picture p a b tail i e
    rw [d,x,y] at h
    exact ⟨i,rfl,e,h⟩
  rintro ⟨i,rfl,e,h⟩
  obtain ⟨_,d,_,x,y⟩ := picture p a b tail i e
  exact ⟨⟨i,rfl,e⟩,by rw [d,x,y];exact h⟩

theorem stopped (p : Program) (a b : Bool) (tail : Row) (n t : Nat)
    (accept : Bool → Pair → Bool) :
    test accept (view (row (stop p n) a b tail) t)=true ↔
      t<7247+8580*n ∧ test accept (view (row p a b tail) t)=true := by
  rw [testIff,testIff]
  constructor
  · rintro ⟨i,rfl,e,g⟩
    have l : i<n := by
      by_cases v : i<n
      · exact v
      have u := e.1
      rw [stop,if_neg v] at u
      contradiction
    rw [visible,stop,if_pos l,priorStop _ _ _ (by omega)] at e
    rw [stop,if_pos l,priorStop _ _ _ (by omega),stopState _ _ _ _ _ (by omega)] at g
    exact ⟨by omega,i,rfl,e,g⟩
  rintro ⟨q,i,rfl,e,g⟩
  have l : i<n := by omega
  refine ⟨i,rfl,?_,?_⟩
  · rw [visible,stop,if_pos l,priorStop _ _ _ (by omega)]
    exact e
  rw [stop,if_pos l,priorStop _ _ _ (by omega),stopState _ _ _ _ _ (by omega)]
  exact g

def finite (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (program fs s) (11*n)) a b (fun _ => false)

def patch (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -10641-137940*(n:Int)≤i then finite fs s a b n i else false

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat)

theorem backgrounds :
    eventuallyRepeats (finite fs s a b n) ∧ ∀i,698≤i → finite fs s a b n i=false :=
  ⟨periodic ..,fun i hi => eastern _ _ _ (fun _ => false) i hi⟩

theorem support (i : Int) (h : i< -10641-137940*(n:Int) ∨ 698≤i) :
    patch fs s a b n i=false := by
  rw [patch]
  split
  · exact (backgrounds fs s a b n).2 i (by omega)
  rfl

theorem finiteLiteral (j : Nat) (l : j<n) :
    let x := -23086-137940*(j:Int)
    finite fs s a b n x=s j ∧ patch fs s a b n x=s j := by
  have e : stop (program fs s) (11*n) (11*j+1)=(32,s j) := by
    rw [stop,if_pos (by omega),parity]
  have v := Branch.literal (stop (program fs s) (11*n)) a b (fun _ => false) (11*j+1)
    (by rw [e];dsimp;decide)
  rw [e] at v
  dsimp only
  rw [patch,if_pos (by omega)]
  have q : finite fs s a b n (-23086-137940*(j:Int))=s j :=
    Eq.trans (congrArg _ (by omega)) v
  exact ⟨q,q⟩

theorem finiteHits (t : Nat) (accept : Bool → Pair → Bool) :
    test accept (view (finite fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (s j) (runState fs s a b j)=true := by
  rw [finite,stopped,hits]
  constructor
  · rintro ⟨q,i,e,h⟩
    exact ⟨i,by unfold tick at e;omega,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold tick at e;omega,i,e,h⟩

theorem finiteAccepts (t : Nat) (accept : Pair → Bool) :
    Branch.test accept (view (finite fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=Short.tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [finite,Branch.stopped,accepts]
  constructor
  · rintro ⟨q,i,e,h⟩
    exact ⟨i,by unfold Short.tick at e;omega,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold Short.tick at e;omega,i,e,h⟩

theorem near (t : Nat) (l : t≤7247+94380*n) :
    Near (view (patch fs s a b n) t) (view (finite fs s a b n) t) := by
  intro i lo _
  apply light_cone
  intro k h _
  rw [patch,if_pos (by unfold Stream.Reader.path at h;omega)]

theorem localTest {x y : Row} (l : Near x y) (accept : Bool → Pair → Bool) :
    test accept x=test accept y := by
  rw [test,test,stamp,stamp,nearMarker l,l 46 (by decide) (by decide),
    l 86 (by decide) (by decide),l 76 (by decide) (by decide)]

theorem patchHits (t : Nat) (l : t≤7247+94380*n) (accept : Bool → Pair → Bool) :
    test accept (view (patch fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (s j) (runState fs s a b j)=true := by
  rw [localTest (near fs s a b n t l),finiteHits]

theorem patchAccepts (t : Nat) (l : t≤7247+94380*n) (accept : Pair → Bool) :
    Branch.test accept (view (patch fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=Short.tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [Branch.localTest (near fs s a b n t l),finiteAccepts]

end Rule30.DrumEast.Lamp.Branch.Mealy

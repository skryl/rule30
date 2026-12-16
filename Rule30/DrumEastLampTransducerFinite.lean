import Rule30.DrumEastLampTransducer

/-! Finite words on the four-state transducer. Repeating western
control produces no extra hits forever. On a finite patch between
zeros, all ticks through a stated horizon are certified. -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame)
open Roll (atSame)
open Stream.Reader (view)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def stop (p : Program) (n : Nat) : Program := fun i =>
  if i<n then p i else (12,false)

theorem tapeLength (p : Program) (j n : Nat) : (tape p j n).length=660*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [tape,List.length_append,ih,issued,count]
    omega

theorem silentTail (p : Program) (n k j : Nat) (l : n≤j) :
    tape (stop p n) (j+1) k=tape (stop p n) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [tape,tape,ih (j+1) (by omega)]
    have u (i : Nat) (v : n≤i) : issued (stop p n) i=Gate.script 12 := by
      rw [issued,show stop p n i=(12,false) by rw [stop,if_neg (by omega)]]
      rfl
    rw [u _ (by omega),u _ l]

theorem periodic (p : Program) (a b : Bool) (tail : Row) (n : Nat) :
    eventuallyRepeats (row (stop p n) a b tail) := by
  let q := stop p n
  have west (j : Nat) (i : Int) (h : i<0) :
      origin q a b tail j i=DrumMirror.Rail.code (tape q j (-i).toNat) i :=
    (active q a b tail j (-i).toNat).tape i (by rw [tapeLength];omega) h
  apply half_period (13*(225+660*(n+1))) (13*(225+660*n)) 12540
    (-12-19*(225+660*((n:Int)+1))) (by decide)
  intro i l
  let k := i+12+19*(225+660*((n:Int)+1))
  have neg : k<0 := by unfold k;omega
  have u := west (n+1) k neg
  have v := west n k neg
  rw [show tape q (n+1) (-k).toNat=tape q n (-k).toNat from silentTail p n _ n (by omega)] at u
  rw [origin,frame] at u v
  rw [Ruler.frame,Ruler.frame,row,DrumMirror.Rail.shifted,DrumMirror.Rail.shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

theorem stopState (p : Program) (n : Nat) (a b : Bool) (i : Nat) (h : i≤n) :
    state (stop p n) a b i=state p a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih (by omega),show stop p n i=p i by rw [stop,if_pos (by omega)]]

theorem testIff (p : Program) (a b : Bool) (tail : Row) (t : Nat) (accept : Pair → Bool) :
    test accept (view (row p a b tail) t)=true ↔
      ∃i,t=7247+8580*i ∧ (p i).1=6 ∧ accept (state p a b (i+1))=true := by
  rw [test,Bool.and_eq_true,classified]
  constructor
  · rintro ⟨⟨i,rfl,e⟩,h⟩
    obtain ⟨_,x,y⟩ := picture p a b tail i e
    rw [x,y] at h
    exact ⟨i,rfl,e,h⟩
  rintro ⟨i,rfl,e,g⟩
  obtain ⟨_,x,y⟩ := picture p a b tail i e
  exact ⟨⟨i,rfl,e⟩,by rw [x,y];exact g⟩

theorem stopped (p : Program) (a b : Bool) (tail : Row) (n t : Nat) (accept : Pair → Bool) :
    test accept (view (row (stop p n) a b tail) t)=true ↔
      t<7247+8580*n ∧ test accept (view (row p a b tail) t)=true := by
  rw [testIff,testIff]
  constructor
  · rintro ⟨i,rfl,e,g⟩
    have l : i<n := by
      by_cases v : i<n
      · exact v
      rw [stop,if_neg v] at e
      contradiction
    rw [stop,if_pos l] at e
    rw [stopState _ _ _ _ _ (by omega)] at g
    exact ⟨by omega,i,rfl,e,g⟩
  rintro ⟨q,i,rfl,e,g⟩
  exact ⟨i,rfl,by rw [stop,if_pos (by omega),e],by rw [stopState _ _ _ _ _ (by omega),g]⟩

def finite (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (program fs s) (22*n)) a b (fun _ => false)

def patch (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -10641-275880*(n:Int)≤i then finite fs s a b n i else false

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat)

theorem backgrounds :
    eventuallyRepeats (finite fs s a b n) ∧ ∀i,698≤i → finite fs s a b n i=false :=
  ⟨periodic ..,fun i hi => eastern _ _ _ (fun _ => false) i hi⟩

theorem support (i : Int) (h : i< -10641-275880*(n:Int) ∨ 698≤i) :
    patch fs s a b n i=false := by
  rw [patch]
  split
  · exact (backgrounds fs s a b n).2 i (by omega)
  rfl

theorem finiteLiteral (j : Nat) (l : j<n) (k : Nat) (g : k<3) (i : Nat) (u : i<7)
    (read : 16≤dispatch (fs j) k i) :
    let x := -10546-12540*(22*(j:Int)+7*(k:Int)+i)
    finite fs s a b n x=s j ∧ patch fs s a b n x=s j := by
  let h := 22*j+7*k+i
  have e : stop (program fs s) (22*n) h=(dispatch (fs j) k i,s j) := by
    rw [stop,if_pos (by unfold h;omega)]
    exact atSlot fs s j k g i u
  have v := literal (stop (program fs s) (22*n)) a b (fun _ => false) h
    (by rw [e];exact read)
  rw [e] at v
  dsimp only
  rw [patch,if_pos (by omega)]
  have q : finite fs s a b n (-10546-12540*(22*(j:Int)+7*(k:Int)+i))=s j :=
    Eq.trans (congrArg _ (by unfold h;omega)) v
  exact ⟨q,q⟩

theorem finiteHits (t : Nat) (accept : Pair → Bool) :
    test accept (view (finite fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [finite,stopped,accepts]
  constructor
  · rintro ⟨q,i,e,h⟩
    exact ⟨i,by unfold tick at e;omega,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold tick at e;omega,i,e,h⟩

theorem localTest {x y : Row} (l : Stream.Reader.Near x y) (accept : Pair → Bool) :
    test accept x=test accept y := by
  have m : observes x=observes y := by
    apply Bool.eq_iff_iff.mpr
    rw [observed,observed]
    constructor
    · intro g i h
      rw [g i h,l _ (by omega) (by omega)]
    intro g i h
    rw [g i h,l _ (by omega) (by omega)]
  rw [test,test,m,l 76 (by decide) (by decide),l 81 (by decide) (by decide)]

theorem patchHits (t : Nat) (l : t≤7247+188760*n) (accept : Pair → Bool) :
    test accept (view (patch fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  have u : Stream.Reader.Near (view (patch fs s a b n) t) (view (finite fs s a b n) t) := by
    intro i lo _
    apply light_cone
    intro k h _
    rw [patch,if_pos (by unfold Stream.Reader.path at h;omega)]
  rw [localTest u,finiteHits]

end Rule30.DrumEast.Lamp.Branch

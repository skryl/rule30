import Rule30.DrumEastLampShortCheck

/-! Ten ordinary instructions plus the marker suffice to realize any
pair of independently specified four-state transitions. At most three
literal copies of the current external input are used. -/
namespace Rule30.DrumEast.Lamp.Branch.Short
open Rotor.Front.Pair.Compass.Cases (band band_at)
open Stream.Reader (view)
open Stream.Logic (table allFunctions)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

def first (f : Transition) := table (fun a b d => (f d a b).1)
def second (f : Transition) := table (fun a b d => (f d a b).2)
def lane (f : Transition) : Index := ⟨(first f).val+256*(second f).val,by
  have := (first f).isLt
  have := (second f).isLt
  omega⟩

theorem low (f : Transition) (d a b : Bool) :
    (band 16 (bit a b d)).testBit (lane f).val=(f d a b).1 := by
  have j : bit a b d<8 := (show ∀a b d,bit a b d<8 by decide) _ _ _
  have i : (lane f).val<2^16 := (lane f).isLt
  rw [band_at (by omega : bit a b d<16),decide_eq_true i,Bool.true_and]
  have u : (lane f).val%2^8=(first f).val := by
    have c := (first f).isLt
    change ((first f).val+256*(second f).val)%256=(first f).val
    omega
  have e : (first f).val.testBit (bit a b d)=(f d a b).1 := allFunctions _ _ _ _
  rw [← u,Nat.testBit_mod_two_pow,decide_eq_true j,Bool.true_and] at e
  exact e

theorem high (f : Transition) (d a b : Bool) :
    (band 16 (8+bit a b d)).testBit (lane f).val=(f d a b).2 := by
  have j : bit a b d<8 := (show ∀a b d,bit a b d<8 by decide) _ _ _
  have i : (lane f).val<2^16 := (lane f).isLt
  rw [band_at (by omega : 8+bit a b d<16),decide_eq_true i,Bool.true_and]
  have u : (lane f).val >>> 8=(second f).val := by
    rw [Nat.shiftRight_eq_div_pow]
    have c := (first f).isLt
    change ((first f).val+256*(second f).val)/256=(second f).val
    omega
  rw [← Nat.testBit_shiftRight,u]
  exact allFunctions _ _ _ _

def code (f : Transition) (i : Nat) := if i=10 then 6 else select (layer i) (lane f)

def fast (fs : Tables) (s : Nat → Bool) : Program :=
  fun i => (code (fs (i/11)) (i%11),s (i/11))

theorem budget (f : Transition) : reads (lane f) 10≤3 := bound _

theorem transition {p : Program} {j : Nat} {f : Transition} {d : Bool}
    (h : ∀i,i<11 → p (j+i)=(code f i,d)) (a b : Bool) :
    let q := state p a b j
    state p a b (j+11)=f d q.1 q.2 := by
  let q := state p a b j
  let i := lane f
  have atStep (k : Nat) (l : k≤10) :
      let z := simulate d q.1 q.2 k
      state p a b (j+k)=(z.1.testBit i.val,z.2.testBit i.val) := by
    induction k with
    | zero =>
      dsimp only [simulate]
      rw [fillBit,fillBit];rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [← Nat.add_assoc,state,h k (by omega),ih (by omega),simulate]
      dsimp only
      rw [outBit,code,if_neg (by omega)]
      rfl
  have e := certified d q.1 q.2
  dsimp only at e
  have u := congrArg (fun w => Nat.testBit w i.val) e.2
  dsimp only at u
  rw [Nat.testBit_xor,high] at u
  rw [state,h 10 (by decide),atStep 10 (by decide)]
  dsimp only
  have g (x y : Bool) : step (code f 10) d (x,y)=(y,xor x y) := by
    rw [code,if_pos rfl]
    exact (show ∀d x y : Bool,step 6 d (x,y)=(y,xor x y) by decide) _ _ _
  rw [g,u,e.1,low]

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j t : Nat)

theorem atSlot (i : Nat) (l : i<11) :
    fast fs s (11*j+i)=(code (fs j) i,s j) := by
  rw [fast,show (11*j+i)/11=j by omega,show (11*j+i)%11=i by omega]

theorem literal (i : Nat) (l : i<10) (h : 16≤select (layer i) (lane (fs j))) :
    row (fast fs s) a b tail (-10546-12540*(11*(j:Int)+i))=s j := by
  have e := Branch.literal (fast fs s) a b tail (11*j+i)
    (by rw [atSlot fs s j i (by omega),code,if_neg (by omega)];exact h)
  rw [atSlot fs s j i (by omega)] at e
  exact Eq.trans (congrArg _ (by omega)) e

theorem boundary (i : Nat) : (fast fs s i).1=6 ↔ i%11=10 := by
  dsimp only [fast,code]
  split
  · simp_all
  rename_i h
  exact iff_of_false (legal _ (k:=i%11) (by omega)).2 h

theorem trajectory : state (fast fs s) a b (11*j)=runState fs s a b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,transition (atSlot fs s j),ih,runState]

def tick (j : Nat) := 93047+94380*j

theorem clock : observes (view (row (fast fs s) a b tail) t)=true ↔ ∃j,t=tick j := by
  rw [classified]
  constructor
  · rintro ⟨i,l,h⟩
    rw [boundary] at h
    exact ⟨i/11,by unfold tick;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨11*i+10,by unfold tick;omega,(boundary ..).mpr (by omega)⟩

theorem pair :
    let z := view (row (fast fs s) a b tail) (tick j)
    (z 76,z 81)=runState fs s a b (j+1) := by
  have h := picture (fast fs s) a b tail (11*j+10) ((boundary ..).mpr (by omega))
  dsimp only at h ⊢
  rw [show 7247+8580*(11*j+10)=tick j by unfold tick;omega,
    show 11*j+10+1=11*(j+1) by omega,trajectory] at h
  exact Prod.ext h.2.1 h.2.2

theorem accepts (accept : Pair → Bool) :
    test accept (view (row (fast fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [test,Bool.and_eq_true,clock]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,by rwa [pair] at h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨⟨i,rfl⟩,by rw [pair,h]⟩

theorem reuse :
    let x := row (fast fs s) a b tail
    let z := view x (tick j)
    let y := view x (tick (j+1))
    (y 76,y 81)=fs (j+1) (s (j+1)) (z 76) (z 81) := by
  have h := pair fs s a b tail j
  dsimp only at h ⊢
  rw [pair,runState]
  exact congrArg (fun q : Pair => fs (j+1) (s (j+1)) q.1 q.2) h.symm

theorem physical :
    let x := row (fast fs s) a b tail
    let q := runState fs s a b (j+1)
    view x (87672+94380*j) 517=q.1 ∧ view x (96252+94380*j) 517=q.2 := by
  have e := trajectory fs s a b (j+1)
  rw [show 11*(j+1)=11*j+10+1 by omega] at e
  have u := port (fast fs s) a b tail (11*j+9)
  have v := port (fast fs s) a b tail (11*j+10)
  rw [show 10452+8580*(11*j+9)=87672+94380*j by omega] at u
  rw [show 10452+8580*(11*j+10)=96252+94380*j by omega] at v
  exact ⟨u.trans (congrArg Prod.fst e),v.trans (congrArg Prod.snd e)⟩

end Rule30.DrumEast.Lamp.Branch.Short

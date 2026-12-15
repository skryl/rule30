import Rule30.CompassBellCrestTempoFieldCarryGate
import Rule30.CompassQueueFlareLateParse

/-! The same Queue reader, including origin age and period, for
both values of the selector and both fresh bits. The second
comparison is at the result of the first raw move. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Fast (Clock Top precision)
open Pulse (Word)
open Rule30.HiddenTile (Strip)
open Watched.Control.Motion.Vault.Ray (walk)

def header := 0x24312
def source : Row := fun i => if i<0 then bit (47+i) else header.testBit i.toNat

theorem top : Top source 0 header := by
  intro i
  rw [source,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem bottom : Base source 0 47 := by
  intro i hi
  rw [source,if_pos hi,Int.sub_zero]

def reader : Clock where
  x := source
  d := 17
  E := 37
  P := 1
  H := top.returns (k:=17) (by decide)
  B j := (17-inspect 0 (2^j)).toNat
  L j := by
    have g := interior 0 (2^j)
    rw [Nat.one_mul,show 17-↑(17-inspect 0 (2^j)).toNat=inspect 0 (2^j) by omega]
    exact bottom.changed j

theorem firstTap : reader.tap 1=14 := by
  apply reader.locate (top.higher 14)
  rw [show reader.P=1 by rfl]
  decide

theorem secondTap : reader.tap 4=10 := by
  apply reader.locate (top.higher 10)
  rw [show reader.P=1 by rfl]
  decide

set_option maxRecDepth 3000 in
theorem bound : reader.tap 9=0 := by
  apply reader.locate top
  rw [show reader.P=1 by rfl]
  decide +kernel

def window (x : Row) (j : Int) (t : Nat) : Row := fun i => run x t (j+23+i+↑t)
def age (a b : Bool) := 2*a.toNat+16*b.toNat

theorem dates (a b : Bool) :
    reader.E+age a b=launch 0 [a,b] ∧ reader.E+(3+16*b.toNat)=launch 3 [b] ∧
      age a b+delay a=3+16*b.toNat := by
  cases a <;> cases b <;> decide

theorem bands (a b : Bool) :
    (∀i : Fin 17,
      (image a b).testBit (24+i.val)=(walk header (age a b)).testBit (1+i.val) ∧
      (Rule30.HiddenTile.Pace.roll (image a b) (delay a)).testBit (24+i.val)=
        (walk header (3+16*b.toNat)).testBit (1+i.val)) ∧
    (image a b).testBit 37=(!a) ∧
    (Rule30.HiddenTile.Pace.roll (image a b) (delay a)).testBit 33=b := by
  cases a <;> cases b <;> decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {t u p : Nat} {w : Word}

theorem matched (s : Strip x j 488 (image a b)) (d : t≤3)
    (e : precision p w=9) (z : reader.E+u=launch p w)
    (h : ∀i : Fin 17,
       (Rule30.HiddenTile.Pace.roll (image a b) t).testBit (24+i.val)=
         (walk header u).testBit (1+i.val)) :
    reader.parse (window x j t) p w=true := by
  have v := (reader.parsed z p w).mpr ⟨rfl,rfl⟩
  rw [Clock.parse,Clock.check,reader.band,e,bound] at v ⊢
  intro i hi li
  change i≤17 at li
  let k : Fin 17 := ⟨(i-1).toNat,by omega⟩
  have f := (Duo.rolled s t (24+k.val) (by omega)).trans (h k)
  have r := f.trans (top.run u (1+k.val)).symm
  rw [show j+↑t+↑(24+k.val : Nat)=j+23+i+↑t by unfold k;dsimp;omega,
      show (0:Int)+↑(1+k.val : Nat)=i by unfold k;dsimp;omega] at r
  apply Eq.trans _ (v _ hi li)
  rw [Clock.row,show reader.P=1 by rfl,Nat.one_mul]
  exact r

theorem duration (h : reader.parse x p (a::w)=true) (i : Nat) :
    reader.RawMove [0] x i ↔ i=skip p a := by
  have g : reader.rawWait [0] x p a w=skip p a := by
    rw [Clock.rawWait]
    cases a
    · simp [Queue.body]
    change skip p true+_*Queue.body (Fast.fetchRaw (Fast.shape (Duo.program false))
      (Fast.raw (Duo.program false)) p)=_
    rw [Fast.fetched]
    change skip p true+_*Queue.body []=_
    rw [Queue.body,Nat.mul_zero,Nat.add_zero]
  constructor
  · rintro ⟨q,u,v,l,rfl⟩
    obtain ⟨rfl,k⟩ := Late.unique l h
    obtain ⟨rfl,rfl⟩ := List.cons.inj k
    exact g
  rintro rfl
  exact ⟨p,a,w,h,g.symm⟩

def Contacts (x : Row) (j : Int) (a b : Bool) :=
  let u := window x j 0
  let v := window x j (delay a)
  reader.parse u 0 [a,b]=true ∧ reader.parse v 3 [b]=true ∧
  u (reader.tap 1)=(!a) ∧ v (reader.tap 4)=b ∧
  (∀i,reader.RawMove [0] u i ↔ i=delay a) ∧
  (∀i,reader.RawMove [0] v i ↔ i=skip 3 b)

theorem contacts (s : Strip x j 488 (image a b)) : Contacts x j a b := by
  obtain ⟨g,h,r⟩ := bands a b
  have u := matched s (t:=0) (by decide) rfl (dates a b).1 (fun i => (g i).1)
  have v := matched s (t:=delay a) (by cases a <;> decide) rfl
    (dates a b).2.1 (fun i => (g i).2)
  refine ⟨u,v,?_,?_,?_,duration v⟩
  · rw [firstTap,window,show j+23+14+↑(0:Nat)=j+↑(37:Nat) by omega]
    exact (s 37 (by decide)).trans h
  · have d : delay a≤3 := by cases a <;> decide
    rw [secondTap,window,show j+23+10+↑(delay a)=j+↑(delay a)+↑(33:Nat) by omega]
    exact (Duo.rolled s (delay a) 33 (by omega)).trans r
  intro i
  rw [duration u,show skip 0 a=delay a by cases a <;> decide]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry

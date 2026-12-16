import Rule30.CouplerBeatCarriage

/-! Exact travel times along an arbitrary length of periodic receiver.
The source is a first low at any strobe, with no restriction to its east. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def site (a : Int) (m : Nat) := a-10*(m:Int)
def hit (k m : Nat) := 8*k+25*m

theorem regain (h : Ready x a) (l : x (a+3)=false) :
    Ready (run x 25) (a-10) ∧ run x 25 (a-10+3)=false := by
  have r := carry h l (by decide : 25≤25)
  rw [Carriage,show a+offset 25=a-10 by unfold offset;omega] at r
  have q : ∀w : Fin 64,(track 25).testBit w.val=true →
      (∀j : Fin 3,w.val.testBit j.val=bit j.val) ∧ w.val.testBit 3=false :=
    by decide +kernel
  have e := q ⟨word (run x 25) (a-10) 6,short ..⟩ r.2
  dsimp only at e
  constructor
  · intro i d
    by_cases p : i<a-10
    · rw [r.1 i p,clock]
      exact same (by omega)
    let j : Fin 3 := ⟨(i-(a-10)).toNat,by omega⟩
    have y : j.val=(i-(a-10)).toNat := rfl
    have z := e.1 j
    rwa [word_bit _ _ (by have := j.isLt;omega),show a-10+↑j.val=i by omega,
      show (j.val:Int)=i-(a-10) by omega] at z
  have p := e.2
  rw [word_bit _ _ (show 3<6 by decide)] at p
  exact p

theorem arrive (h : Ready x a) (g : FirstLow x a k) (m : Nat) :
    Ready (run x (hit k m)) (site a m) ∧
      run x (hit k m) (site a m+3)=false := by
  induction m with
  | zero =>
    rw [show hit k 0=8*k by simp [hit],show site a 0=a by simp [site]]
    exact ⟨ready h g.2,g.1⟩
  | succ m ih =>
    rw [show hit k (m+1)=hit k m+25 by unfold hit;omega,
      show site a (m+1)=site a m-10 by unfold site;omega,run_add]
    exact regain ih.1 ih.2

theorem wait (h : Ready x a) (g : Through x a k) (l : t<8*(k+1)) (d : i≤a-1) :
    run x t i=clock a t i := by
  by_cases p : i=a-1
  · rw [p,←orbit]
    exact follows h g l
  have s := ready h (k:=t/8) (fun j r => g j (by omega))
  have e := (reached s rfl (by omega : t%8≤8)).1 i (by omega)
  rw [←run_add,show 8*(t/8)+t%8=t by omega] at e
  rw [e,clock,clock]
  exact same (by omega)

theorem before (h : Ready x a) (g : FirstLow x a k) (l : t<hit k m) (d : i≤site a m-1) :
    run x t i=clock a t i := by
  by_cases b : t<8*k
  · exact wait h g.2 (by omega) (by unfold site at d;omega)
  let j := (t-8*k)/25
  let r := (t-8*k)%25
  have ds : hit k j+r=t := by unfold hit j r;omega
  have le : r<25 := Nat.mod_lt _ (by decide)
  have p : i<site a j+offset r := by unfold site offset at *;unfold hit at *;omega
  have v := arrive h g j
  have z := (carry v.1 v.2 (Nat.le_of_lt le)).1 i p
  rw [←run_add,ds] at z
  rw [z,clock,clock]
  exact same (by unfold site;unfold hit at ds;omega)

theorem unbroken (h : Ready x a) (g : FirstLow x a k) (l : t<hit k m+8) :
    run x t (site a m-1)=clock a t (site a m-1) := by
  by_cases d : t<hit k m
  · exact before h g d (by omega)
  have z := steady (arrive h g m).1 (by omega : t-hit k m<8)
  rw [←run_add,show hit k m+(t-hit k m)=t by omega] at z
  rw [z,clock,clock]
  exact same (by unfold site hit at *;omega)

theorem highPair (a : Int) (m t : Nat) :
    clock a t (site a m-1)=true ∨ clock a (t+1) (site a m-1)=true := by
  have r := noAdjacent (t+7*m)
  rw [clock,clock,same (i:=site a m-1-a+10*↑t) (p:=-1+10*↑(t+7*m : Nat))
    (by unfold site;omega),
    same (i:=site a m-1-a+10*↑(t+1:Nat)) (p:=-1+10*(↑(t+7*m:Nat)+1))
      (by unfold site;omega)]
  exact r

theorem distant (h : Ready x a) (g : FirstLow x a k) (m : Nat) :
    FirstPair x (site a m-1) (hit k m+8) := by
  have u := arrive h g m
  have p := timed u.1 (k:=0) ⟨u.2,fun j d => by omega⟩
  constructor
  · refine ⟨by omega,?_,?_⟩
    · rw [show hit k m+8-1=hit k m+7 by omega,run_add]
      exact p.1.2.1
    rw [run_add]
    exact p.1.2.2
  rintro t l ⟨v,w,z⟩
  rw [unbroken h g (by omega : t-1<hit k m+8)] at w
  rw [unbroken h g l] at z
  have q := highPair a m (t-1)
  rw [show t-1+1=t by omega] at q
  rcases q with e|e
  · rw [e] at w; contradiction
  rw [e] at z; contradiction

end Rule30.Coupler.Beat

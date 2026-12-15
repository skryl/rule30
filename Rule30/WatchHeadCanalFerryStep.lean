import Rule30.WatchHeadCanalFerryWall

/-! One block preserves every cell below the register's new
position. A four-tick sample on the eastward moving ray may be
changed together with all higher cells. -/
namespace Rule30.Cable.Ferry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Center.Reverse (word)
open Center (word_bit)
open Dual.Guard (same reading)

def Below (x y : Row) (m : Int) := ∀i<m,x i=y i
def Ready (x : Row) (m : Int) (k : Nat) := ∀i,m-8-14*↑k≤i → i<m → x i=medium m i
def Fresh (x z : Row) (m : Int) := Below z (run x 4) (m+4)
variable {m : Int} {k : Nat} {x y z : Row}

theorem Ready.lower (h : Ready x m k) (a : Below y x m) : Ready y m k :=
  fun i l r => (a i r).trans (h i l r)

theorem Ready.window (h : Ready x m (k+1)) : Center.Reverse.word x (m-22) 22=plate :=
  (same (fun i l r => h i (by omega) (by omega))).trans (launch m)

theorem Fresh.west (u : Fresh x z m) (i : Int) (l : i<m-11) :
    run z 7 i=run x 11 i := by
  rw [show 11=4+7 from rfl,run_add]
  exact (Sluice.ordinary z (m+4) 7).west (x:=run x 4) u 7 (by decide) i (by omega)

theorem Ready.recovers (h : Ready x m (k+1)) (u : Fresh x z m) :
    Ready (run z 7) (m-3) k ∧ run z 7 (m-3)=x m := by
  have a := splice h.window u
  constructor
  · intro i l r
    by_cases s : i<m-11
    · rw [u.west i s,←Ferry.lower m i s]
      have e : word x (i-11) 23=word (medium m) (i-11) 23 :=
        same (fun j v w => h j (by omega) (by omega))
      have f := reading x (i-11) 11 (k:=0) (w:=23) (by decide)
      rw [e,reading _ _ _ (by decide),show i-11+↑(11:Nat)+↑(0:Nat)=i by omega] at f
      exact f.symm
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-11+↑j := ⟨(i-(m-11)).toNat,by omega⟩
    rw [←word_bit (run z 7) (m-11) (show j<9 by omega),a,medium,
      show m-11+↑j-(m-3)=-8+↑j by omega]
    have p : ∀b : Bool, ∀w : Fin 8,(19+256*b.toNat).testBit w.val=wall (-8+↑w.val) := by
      decide +kernel
    exact p (x m) ⟨j,by omega⟩
  have f := word_bit (run z 7) (m-11) (show 8<9 by decide)
  rw [a,show m-11+↑(8:Nat)=m-3 by omega] at f
  rw [←f]
  cases x m <;> decide

theorem Ready.step (h : Ready y m (k+1)) : Ready (run y 11) (m-3) k := by
  rw [show 11=4+7 from rfl,run_add]
  exact (h.recovers (z:=run y 4) (fun _ _ => rfl)).1

theorem Ready.protected (h : Ready y m (k+1)) (a : Below x y m) (u : Fresh x z m) :
    Below (run z 7) (run y 11) (m-3) ∧ run z 7 (m-3)=x m := by
  obtain ⟨q,r⟩ := (h.lower a).recovers u
  refine ⟨?_,r⟩
  intro i l
  by_cases s : i<m-11
  · rw [u.west i s]
    exact (Sluice.ordinary x m 11).west (x:=y) a 11 (by decide) i (by omega)
  exact (q i (by omega) l).trans (h.step i (by omega) l).symm

end Rule30.Cable.Ferry

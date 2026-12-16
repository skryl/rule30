import Rule30.TrackReturnBoard

/-! Probe-to-contact transfer. Fix only the strict east at the
canonical probe. Any bit supplied on the moving ray there becomes
the later contact, for arbitrary changes to everything west of the ray.
This does not constrain the other cells at the later contact time. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


open Solo.Gate (port)
open TrackSync (replace)
variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

theorem transfer (x z : Row) (i : Int) (d : Nat) (e : ∀j>i,z j=x j)
    (a : run x d (i+↑d)=x i) :
    run z d (i+↑d)=z i := by
  by_cases c : z i=x i
  · rw [c,←a]
    apply light_cone
    intro j l _
    by_cases t : i=j
    · rw [←t,c]
    exact e j (by omega)
  have p : Rightmost z x i := ⟨c,e⟩
  have w := (p.after d).1
  rw [a] at w
  cases t : x i <;> simp [t] at c w <;> rw [c,w]

def Batch.point := (v.computer b m n).tap (pin h)+↑(v.early b)

theorem Batch.transferAt (z : Row) (e : ∀j>v.point b m n,z j=run (v.computer b m n).x (v.early b) j) :
    run z (v.capture m-v.early b) (port (v.capture m) n)=z (v.point b m n) := by
  let x := (v.computer b m n).x
  let i := v.point b m n
  let d := v.capture m-v.early b
  have f : v.early b+d=v.capture m := Nat.add_sub_of_le (Nat.le_of_lt (v.order b m))
  have g : i+↑d=port (v.capture m) n := by
    rw [←v.whereAt b m n]
    unfold i point;omega
  have a : run (run x (v.early b)) d (i+↑d)=run x (v.early b) i := by
    rw [←run_add,f,g]
    exact (v.late b m n).trans (v.source b m n).symm
  rw [←g]
  exact transfer _ _ _ _ e a

theorem Batch.inject (a : Bool) :
    let z := replace (v.computer b m n).x (v.early b) (v.point b m n) a
    run z (v.capture m-v.early b) (port (v.capture m) n)=a := by
  dsimp only
  rw [v.transferAt b m n _ (by intro j l;rw [replace,if_neg (by omega)])]
  rw [replace,if_pos rfl]

end Rule30.TrackReturn

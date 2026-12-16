import Rule30.DrumPitchPortReady
import Rule30.DrumPitchTag
import Rule30.DrumPitchPortSignal

/-! An autonomous periodic program and a distinct external write test.
At each selector block the two live cells control the new value. -/
namespace Rule30.DrumPitch.Port
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

def offset (R : Nat) := 4*R-2

theorem dimensions (R : Nat) (h : 2≤R) : period (offset R+1)=Pitch.width R ∧
    15*R≤period (offset R) ∧ period (offset R)+5=Pitch.width R := by
  unfold offset period Pitch.width
  omega

theorem orbit (n : Nat) (a c : List Op) (o : Op) (b : Bool) (tail : Row)
    (r k : Nat) (l : k≤n) :
    let p := a++o::c
    let x := row n p b tail
    let t := cycle n p*r+period (n+1)*a.length
    let j := t+issueAt k
    let m := t+period (n+1)
    let h := t+period n
    let d := run x (39*h) (-8-18*(h:Int))
    let v := run x (39*h) (-5-18*(h:Int))
    Tern.pin x t=eval a (state p b r) ∧
    Tern.lamp x j=Tern.pin x t ∧
    d=o.data ∧ v=o.mask ∧
    Tern.pin x m=xor (d && (Tern.lamp x j || !v)) o.invert ∧ Tern.holds x m 0 := by
  let p := a++o::c
  let t := cycle n p*r+period (n+1)*a.length
  let x := row n p b tail
  have u := (ready n (p:=p) (by simp [p];omega) b tail).epoch r
  have z := atSlot (p:=a) (r:=c) o (ys:=[]) (u 1)
  rw [← add,← location] at z
  have g := (given z).1
  have d := sample z l
  have e := wires z
  have y := next z
  have m := given y
  rw [tapAt] at g
  rw [location,← add,← location,lightAt] at d
  rw [location,← add,← location] at e
  rw [location,← add,← location,tapAt,← display] at m
  have da : run x (39*(t+period n)) (-8-18*((t+period n:Int)))=o.data := by
    refine Eq.trans ?_ e.1
    change run x _ _=stage x (t+period n) (-4)
    rw [stage]
    congr 1
  have va : run x (39*(t+period n)) (-5-18*((t+period n:Int)))=o.mask := by
    refine Eq.trans ?_ e.2
    change run x _ _=stage x (t+period n) (-1)
    rw [stage]
    congr 1
  refine ⟨g,d.trans g.symm,da,va,?_,m.2⟩
  have lamp : Tern.lamp x (t+issueAt k)=eval a (state p b r) := d
  change Tern.pin x _=xor (run x (39*(t+period n)) (-8-18*((t+period n:Int))) &&
    (Tern.lamp x (t+issueAt k) || !run x (39*(t+period n)) (-5-18*((t+period n:Int))))) _
  rw [da,va,lamp]
  exact m.1

theorem sensitiveAt (n : Nat) (a c : List Op) (o : Op) (b : Bool) (tail : Row)
    (r k : Nat) (l : k≤n) :
    let p := a++o::c
    let x := row n p b tail
    let t := cycle n p*r+period (n+1)*a.length
    let j := t+issueAt k
    let m := t+period (n+1)
    run (Tern.invert x j) (39*m-(39*j+8)) (site m)≠Tern.pin x m ↔
      o.data=true ∧ o.mask=true := by
  let p := a++o::c
  let t := cycle n p*r+period (n+1)*a.length
  let x := row n p b tail
  have h := (ready n (p:=p) (by simp [p];omega) b tail).epoch r
  have z := atSlot (p:=a) (r:=c) o (ys:=[]) (h 1)
  rw [← add] at z
  have g := sensitive z l
  dsimp only at g
  rw [← add,← add,← location,← location,afterVeto,tapAt] at g
  have d : t+issueAt k+1+(5*(n-k)+5)=t+period (n+1) := by unfold issueAt period;omega
  have e : 31+39*(5*(n-k)+5)=39*(t+period (n+1))-(39*(t+issueAt k)+8) := by omega
  change run (veto x (t+issueAt k)) (31+39*(5*(n-k)+5)) (site (t+issueAt k+1+(5*(n-k)+5)))≠
      run x (39*(t+period (n+1))) (site (t+period (n+1))) ↔ _ at g
  rw [d,e] at g
  exact g

def edit (n : Nat) (x : Row) (u v : Bool) :=
  advance (put (advance x (period n)) u v) 5

def drive (n : Nat) : List (Bool × Bool) → Row → Row
  | [],x => x
  | (u,v)::ps,x => drive n ps (edit n x u v)

def fold (w : Bool) : List (Bool × Bool) → Bool → Bool
  | [],b => b
  | (u,v)::ps,b => fold w ps (result w u v b)

theorem controlled {n : Nat} {x : Row} {w b : Bool} (h : Live (n+1) w x b)
    (ps : List (Bool × Bool)) : Live (n+1) w (drive n ps x) (fold w ps b) := by
  induction ps generalizing x b with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    exact ih (quietSlot h u v)

theorem loadFresh {n : Nat} {x : Row} {b : Bool} (h : Live (n+1) false x b) (u : Bool) :
    Live (n+1) false (edit n x u false) u := by
  have z := quietSlot h u false
  rw [show result false u false b=u by cases u <;> cases b <;> rfl] at z
  exact z

theorem retain {n : Nat} {x : Row} {b : Bool} (h : Live (n+1) false x b) (u : Bool) :
    Live (n+1) false (edit n x u true) (u && b) := by
  have z := quietSlot h u true
  rw [show result false u true b=(u && b) by cases u <;> cases b <;> rfl] at z
  exact z

end Rule30.DrumPitch.Port

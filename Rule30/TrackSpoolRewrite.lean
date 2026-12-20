import Rule30.TrackSpoolRedirect

/-! A single generated X site is a program-bit intervention point.
Using exactly the original observer and end guard, ALL later
scheduled complete configurations agree with changing that bit of
the useful input. The surrounding raw rows need not coincide. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Front
set_option Elab.async false
set_option maxHeartbeats 1200000

def Covered (x : Row) (d k : Nat) (y : Bool) (z : Int) (bs : Word) :=
  ∀ (i : Nat) (b : Bool),bs[i]?=some b →
    Shows x (center d z i) (live d k) (cold d k) y b

variable {x : Row} {d j k n : Nat} {z : Int} {a b y : Bool} {bs : Word}

theorem whole (p : Covered x d k y z bs) :
    sections x d k y z bs.length=Lanes.text true y (word d k bs) := by
  induction bs generalizing z with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have f : Shows x z (live d k) (cold d k) y b := by simpa [center] using p 0 b rfl
    have r : Covered x d k y (z+pitch d) bs := by
      intro i v h
      rw [←step]
      exact p (i+1) v (by simpa using h)
    have t := congrArg CTS.Config.tape (projection f)
    change tapeAt x z (live d k) (cold d k) y=Lanes.text true y (piece d k b) at t
    rw [List.length_cons,sections,t,ih r,word,word,List.flatMap_cons,Lanes.text_append]

theorem replace (h : Ready x d z bs) (e : n<bs.length) (a : Bool)
    (q : Future j k y) (l : k≤d+1) :
    Covered (resume x (center d z n) d j a k y) d k y z (bs.set n a) := by
  intro i b u
  rw [List.getElem?_set] at u
  by_cases r : n=i
  · subst i
    rw [if_pos rfl,if_pos e,Option.some.injEq] at u
    subst b
    exact change (h n bs[n] (List.getElem?_eq_getElem e)) q l a
  rw [if_neg r] at u
  exact other (h i b u) (Ne.symm r) q l a

theorem sameGuard (x : Row) (z : Int) (d i n : Nat) (a : Bool) (q : Future j k y) (l : k≤d+1) :
    flag (resume x (center d z n) d j a k y) d z (clock d k y) i=
      flag (run x (clock d k y)) d z (clock d k y) i := by
  let r := clock d k y-clock d j false
  let s := center d z i+1+↑(clock d k y)
  have c : clock d k y≤horizon d := timeBound _ _ l _
  have u : clock d j false<clock d k y := strictly (after d q)
  have e : clock d j false+r=clock d k y := Nat.add_sub_of_le (Nat.le_of_lt u)
  have v : 2*clock d k y+1≤radius d := by unfold radius;omega
  have p := contactBounds d j (by unfold Future at q;omega) (center d z n)
  have h (w : Int) (f : s-↑r-1<w) (g : w≤s+↑r) :
      edit x (center d z n) d j a w=run x (clock d j false) w := by
    rw [edit,pulse,Window.setAt]
    suffices t : w≠site (center d z n) (boundary (live d j) false)
        (boundary (live d j) false) from if_neg t
    unfold s at *
    rcases Nat.lt_trichotomy i n with m|m|m
    · have t := gap d z m
      unfold pitch at t;omega
    · subst i;omega
    have t := gap d z m
    have := positive d
    omega
  have t := Lanes.inside h r s (by omega) (by omega)
  rw [←run_add,e] at t
  exact t

theorem probeSame (x : Row) (d n : Nat) (a : Bool) (q : Future j k y) (l : k≤d+1) (fuel : Nat) :
    probe (resume x (center d 252 n) d j a k y) d (clock d k y) fuel=
      probe (run x (clock d k y)) d (clock d k y) fuel := by
  rw [probe,probe]
  exact congrArg (fun f => (List.range fuel).find? f)
    (funext fun i => sameGuard x 252 d i n a q l)

theorem causalRead (bs : Word) (d j k n : Nat) (a y : Bool) (e : n<bs.length)
    (q : Future j k y) (l : k≤d+1) (fuel : Nat) :
    decode (resume ((encoding d).row bs) (center d 252 n) d j a k y) d k y fuel=
      if bs.length<fuel then some (iterateSource CTS.next (source d (bs.set n a))
        (Code.elapsed (source d (bs.set n a)) (2*k+y.toNat))) else none := by
  rw [decode,probeSame _ _ _ _ q l,
    widthRead d bs (clock d k y) (timeBound d k l y) (five (boundary (live d k) y)),Code.source]
  split
  · apply congrArg some
    have h : Ready ((encoding d).row bs) d 252 bs := by rw [installedCode];apply safe
    have p := replace h e a q l
    have len : 0<(bs.set n a).length := by rw [List.length_set];omega
    have c := (p 0 (bs.set n a)[0] (List.getElem?_eq_getElem len)).phase
    simp only [center,Int.natCast_zero,Int.mul_zero,Int.add_zero] at c
    have sam := whole p
    rw [List.length_set] at sam
    rw [read,sam,tape _ _ l]
    simpa only [center] using congrArg
      (fun v => (⟨Weave.slot v,Lanes.text true y (word d k (bs.set n a))⟩ : Window.Config)) c
  rfl

theorem switchSite (bs : Word) (d j n : Nat) (l : j≤d+1) (e : n<bs.length) :
    let z := center d 252 n
    let r := boundary (live d j) false
    run ((encoding d).row bs) (clock d j false) (site z r r)=bs[n] := by
  have a := (sizes d j).1
  have h := safe d 252 bs n bs[n] (List.getElem?_eq_getElem e)
  have p := (displayed h l false).active (live d j-1) (by omega) 1 (by decide)
  rw [inputSite a] at p
  rw [installedCode]
  exact p

end Rule30.TrackSpool.Depth

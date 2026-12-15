import Rule30.CompassQueueFlareKeyQueue
import Rule30.CompassQueueFlareLateRun

/-! Intervention at the actual generated head. The general edit
lemma removes every possible true-head parse at the current
observation. It does not require a replacement tape to parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open Fast (Clock precision digit)
open CTS (initial next)
open Focus.Path (state elapsed)
open Prefix (alarm)

variable {c : Clock} {n j : Nat} {w : Word}

def damaged (c : Clock) (n j : Nat) := Copy.flip (c.row n) (c.tap (j+1))

private theorem reference (k : Nat) (v : Word) (r : Nat) (a : r≤precision k v) :
    (c.E+c.offset (launch k v) (precision k v))%2^r=launch k v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem disarm (e : c.E+n=launch j (true::w)) (k : Nat) (u : Word) :
    c.parse (damaged c n j) k (true::u)≠true := by
  intro h
  let v := true::u
  let m := c.offset (launch k v) (precision k v)
  have z : ∀ i>c.tap (precision k v), i≤c.d → damaged c n j i=c.row m i :=
    (c.band ..).mp h
  have cmp (r : Nat) (l : r≤j+1) (a : r<precision k v) :
      launch j (true::w)%2^r=launch k v%2^r := by
    have y : c.matchesAt (c.row n) (c.row m) r=true := by
      rw [c.band]
      intro i p q
      have d : c.tap (j+1)≤c.tap r := by
        rcases Nat.eq_or_lt_of_le l with f|f
        · rw [f];omega
        exact Int.le_of_lt (c.decreasing f)
      have g := z i (Int.lt_trans (c.decreasing a) p) q
      rwa [damaged,Copy.flip,if_neg (by omega)] at g
    have g := (c.residue ..).mp y
    have s := reference (c:=c) k v r (Nat.le_of_lt a)
    rw [←e,←s,←Nat.add_mod_mod,g,Nat.add_mod_mod]
  rcases Nat.lt_trichotomy j k with l|l|l
  · have g := cmp (j+1) (by omega) (by unfold precision;omega)
    have a : 2^(j+1) ∣ launch k v := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (aligned ..)
    rw [digit,Nat.mod_eq_zero_of_dvd a] at g
    exact Nat.ne_of_gt (Nat.two_pow_pos j) g
  · subst k
    have d : j+2≤precision j v := by unfold precision;omega
    have l : c.check (c.row n) (launch j v) (j+2)=true := by
      rw [c.test,e,Key.digits,Key.digits];rfl
    have r : c.check (c.row m) (launch j v) (j+2)=true :=
      (c.test ..).mpr (reference _ _ _ d)
    have q : c.tap (j+1)≤c.d := by unfold Clock.tap;omega
    have d := ((c.band ..).mp l _ (c.decrease _) q).trans
      ((c.band ..).mp r _ (c.decrease _) q).symm
    have g := z _ (c.decreasing (show j+1<precision j v by omega)) q
    rw [damaged,Copy.flip,if_pos rfl,d] at g
    simp at g
  have g := cmp (k+1) (by omega) (by unfold precision;omega)
  have a : 2^(k+1) ∣ launch j (true::w) := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (aligned ..)
  rw [Nat.mod_eq_zero_of_dvd a,digit] at g
  exact Nat.ne_of_gt (Nat.two_pow_pos k) g.symm


theorem editedFrame (c : Clock) (n j : Nat) :
    (fun i : Int => Copy.flip (run c.x (c.P*n)) (c.tap (j+1)+↑(c.P*n)) (i+↑(c.P*n)))=
      damaged c n j := by
  funext i
  rw [damaged,Copy.flip,Copy.flip,Clock.row,Ruler.frame]
  simp only [Int.add_left_inj]

variable (k : Nat → Nat)
def contact := coord (gates k [true]) 165

theorem atHead :
    let q := reader (ops k) [true]
    q.E+49=launch 3 [true] ∧
    q.tap 4+98=contact k ∧
    q.row 49 (q.tap 4)=Key.polarity q 3 ∧
    (fun i : Int => erase k [true] (i+98))=damaged q 49 3 := by
  let q := reader (ops k) [true]
  have e : q.E+49=launch 3 [true] := by change launch 0 [true]+49=_;decide
  have a : q.tap 4+98=contact k := by
    rw [show q.tap 4=coord (gates k [true]) 67 from (taps ..).2,contact]
    unfold coord
    omega
  refine ⟨e,a,(Key.head e).mpr rfl,?_⟩
  have edit := editedFrame q 49 3
  rw [show q.P*49=98 from rfl,show q.tap (3+1)+↑(98:Nat)=contact k from a,
    show q.x=(code k).row [true] from placed ..] at edit
  exact edit

theorem generated :
    let q := reader (ops k) [true]
    (∀ t,q.RawMove [1,0] (q.row 0) t ↔ t=49) ∧
    ¬q.Mark 2 1 (q.row 0) ∧
    q.State (next (initial program [true])) 49 ∧
    q.parse (q.row 49) 3 [true]=true ∧
    q.Mark 2 1 (q.row 49) ∧
    ¬q.Mark 2 1 (fun i : Int => erase k [true] (i+98)) := by
  let q := reader (ops k) [true]
  have a : q.E+0=launch 0 [true] := rfl
  have e : q.E+49=launch 3 [true] := (atHead k).1
  have p := (q.parsed e ..).mpr ⟨rfl,rfl⟩
  refine ⟨fun t => q.rawMove (p:=program) (loaded ..) a t,?_,
    ⟨3,rfl,e⟩,p,⟨3,[],rfl,p⟩,?_⟩
  · rintro ⟨j,u,g,h⟩
    rw [((q.parsed a ..).mp h).1] at g
    exact (by decide : ¬0/3%2=1) g
  rw [(atHead k).2.2.2]
  rintro ⟨j,u,_,h⟩
  exact disarm e j u h

theorem contrast :
    let q := reader (ops k) [true]
    q.parse (q.row 33) 3 [false]=true ∧
    Rightmost (q.row 49) (q.row 33) (q.tap 4) ∧
    ∀ i≥q.tap 4,erase k [true] (i+98)=q.row 33 i := by
  let q := reader (ops k) [true]
  have g : q.E+33=launch 3 [false] := by change launch 0 [true]+33=_;decide
  have z := q.contrast (atHead k).1 g
  refine ⟨(q.parsed g ..).mpr ⟨rfl,rfl⟩,z,?_⟩
  intro i h
  have a : erase k [true] (i+98)=damaged q 49 3 i := congrFun (atHead k).2.2.2 i
  rw [a,damaged,Copy.flip]
  split
  · rename_i e
    rw [e,←Bool.eq_not_of_ne (Ne.symm z.1)]
  rename_i e
  exact z.2 i (by change i≠q.tap 4 at e;change q.tap 4≤i at h;change q.tap 4<i;omega)

theorem extinguished :
    first ((code k).row [true]) (deadline k 1) ∧
    (∀ t,¬alarm.fires (run (erase k [true]) t)) ∧
    ∀ t,¬alarm.fires (run ((code k).row [false]) t) := by
  refine ⟨positive k [true] ((language _).mpr (by simp)),?_,
    silent k [false] (runOff 0 _ (by simp))⟩
  exact fun t h => (by simp : true∉[true].drop 1) ((erased k [true]).mp ⟨t,h⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late

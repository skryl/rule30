import Rule30.ForwardLoomMedianCode

/-! At every generated pass there is a genuine physical Queue
parse. At the final command its first two bits are always
complementary. The first one alone selects the mark. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Ruler (frame)

def stamp (w : Bits) (j : Nat) := Toll.period*elapsed program w j

variable {d : Nat} {u v : Bits} (h : Fits d u v)
def reader := (plan h).clock

private theorem sameRow (p : Toll.Port) : p.physical=p.clock.x := rfl

theorem actual : code.row (raw d u v)=(reader h).x := (row h).trans (sameRow _)

theorem loaded : (reader h).Loaded program := (plan h).loaded (active d u v)

theorem entry : (reader h).E=launch 0 (raw d u v) := rfl

theorem frequency : (reader h).P=Toll.period := period

theorem location : (reader h).tap (address d+1)=ray d :=
  (plan h).selected.trans (atRay h)

theorem reports (j : Nat) :
    (reader h).RawReport (shape program) 22 j 0 ↔ Mark (At (beginAt d u v) j) :=
  ((reader h).rawMarkedStep (p:=target) (loaded h)
    ((reader h).start (entry h)) j).symm

theorem moving {j : Nat} (a : Focus.Path.live program (raw d u v) (j+1)) :
    let q := reader h
    let t := elapsed program (raw d u v) j
    let z := state program (raw d u v) j
    q.State z t ∧ q.parse (q.row t) (3*j) z.tape=true ∧
      ∃ k,0<k ∧ (∀ r,q.RawMove (shape program) (q.row t) r ↔ r=k) ∧
        t+k=elapsed program (raw d u v) (j+1) ∧ q.State (CTS.next z) (t+k) :=
  Focus.Path.move (loaded h) (entry h) a

theorem passes {j : Nat} (l : j≤d) :
    let k := size d+(work d-work j)
    let q := reader h
    let a := elapsed program (raw d u v) k
    ∃ n c, radius j n ∧ (n=3^j ∧ c=true ↔ u.count true=v.count true) ∧
      state program (raw d u v) k=stage j n c ∧ q.parse (q.row a) (3*k) (tape j n c)=true := by
  obtain ⟨n,c,e,f,g⟩ := generated h l
  let k := size d+(work d-work j)
  have r : Focus.Path.live program (raw d u v) (k+1) := by
    intro i hi;apply live h;unfold k at hi;unfold index;omega
  have z : state program (raw d u v) k=stage j n c := g.1
  have a := (moving h r).2.1
  rw [z] at a
  exact ⟨n,c,e,f,z,a⟩

include h in
theorem eastern (b : Bool) (i : Int) (l : 0≤i) :
    frame (code.row (raw d u v)) (time d u v b) (ray d+i)=
    (basis d).row (rank d b) ((basis d).tap (address d+1)+i) := by
  have z := (plan h).trace (time d u v b) (ray d+i) (by rw [atRay];omega)
  rw [atStart,show ray d+i+((basis d).tap (address d+1)-ray d)=
    (basis d).tap (address d+1)+i by omega] at z
  rw [row h,←arrival h b,←Focus.aged,time,←period]
  rw [time,←period] at z
  exact z

include h in
theorem sense (b : Bool) :
    run (code.row (raw d u v)) (time d u v b) (ray d+↑(time d u v b))=b := by
  have z := eastern h b 0 (by omega)
  rw [Int.add_zero,Int.add_zero,frame,←arrival h b,←Focus.aged] at z
  have e := phase h b
  dsimp only [offered] at e
  rw [Focus.location] at e
  exact z.trans e

theorem sampled (b : Bool) :
    let q := reader h
    q.row (age d u v b) (q.tap (address d+1))=b := by
  dsimp only
  rw [Clock.row,location,frequency,←actual h]
  exact sense h b

theorem parsed (b : Bool) :
    let q := reader h
    ∀ j w,q.parse (q.row (age d u v b)) j w=true ↔ j=address d ∧ w=payload b := by
  have z : (reader h).E+age d u v b=launch (address d) (payload b) := arrival h b
  exact (reader h).parsed z

theorem command :
    let q := reader h
    let w := raw d u v
    let a := elapsed program w (index d)
    let b := choice u v
    let t := stamp w (index d)
    state program w (index d)=finish b ∧ q.parse (q.row a) (address d) (payload b)=true ∧
    q.row a (q.tap (address d+1))=b ∧ run (code.row w) t (ray d+↑t)=b ∧
    (q.RawReport (shape program) 22 (index d) 0 ↔ b=true) ∧
    (∀ k<index d,¬q.RawReport (shape program) 22 k 0) := by
  dsimp only [stamp]
  rw [(real h).2,reports h,accepted h]
  exact ⟨(real h).1,(parsed h _ _ _).mpr ⟨rfl,rfl⟩,sampled h _,sense h _,
    (decide_eq_true_iff).symm,fun k l p => (walk h).2 _ l ((reports h _).mp p)⟩

end Rule30.ForwardLoom.Median

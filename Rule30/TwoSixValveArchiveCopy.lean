import Rule30.TwoSixValveArchiveWire

/-!
The archived record may have arbitrarily many digits. Each
iteration uses just one protected source and one destination.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Port Valid Pass Machine Move)
open Log (address Entry)

def Saved (s : Board) (o j : Nat) (ds : List Nat) :=
  ∀ i (l : i<ds.length), Log.cell s o (j+i)=ds[i]

inductive Copy (s : Board) (o : Nat) : Port → Nat → Nat → Port → Prop where
  | done (u : Port) (j : Nat) : Copy s o u j 0 u
  | more {u v q : Port} {j n : Nat} :
      Mirror s u (address o j) 0 v → Copy s o v (j+1) n q → Copy s o u j (n+1) q

variable {s : Board} {u v : Port} {o j k d b : Nat} {ds : List Nat}

theorem Saved.first (g : Saved (s.after u.now) o j (d::ds))
    (l : address o (j+(d::ds).length)≤u.width) : Source s u (address o j) d := by
  have x := g 0 (by simp)
  apply source x
  simp only [address,List.length_cons] at l ⊢
  omega

theorem Saved.tail {lag n i : Nat} {goal : Arithmetic.Tape}
    (h : Valid s u) (g : Saved (s.after u.now) o j (d::ds))
    (l : address o (j+(d::ds).length)≤u.width)
    (t : Move s u lag n goal i v) (a : i≤n) : Saved (s.after v.now) o (j+1) ds := by
  intro r e
  have f := g (r+1) (by simp [e])
  rw [List.getElem_cons_succ,show j+(r+1)=j+1+r by omega] at f
  have p : address o (j+1+r)+2<u.width := by
    simp only [address,List.length_cons] at l ⊢
    omega
  have b (x : Nat) (y : x<u.width) :
      (s.after v.now).read x=(s.after u.now).read x := by
    rw [←Pipe.read h.1,←Pipe.read h.1,t.kept h a y]
  rw [←f,Log.cell,Log.cell,b _ (by omega),b _ (by omega),b _ p]

theorem copy (h : Valid s u) (g : Saved (s.after u.now) o j ds)
    (l : address o (j+ds.length)≤u.width) :
    Copy s o u j ds.length v ↔ Pass s u ds v := by
  induction ds generalizing u j with
  | nil =>
    constructor
    · intro e;cases e;exact .nil _
    intro e;cases e;exact .done _ _
  | cons d ds ih =>
    have eq := fun b => mirror (v:=b) (k:=0) h (by decide) (g.first l)
    have em (b : Port) : Mirror s u (address o j) 0 b ↔ Track.Write s u 0 d b := by
      simpa only [Nat.zero_add] using eq b
    have rest {b : Port} (t : Track.Write s u 0 d b) :
        Copy s o b (j+1) ds.length v ↔ Pass s b ds v := by
      obtain ⟨r,y,_⟩ := Move.result h t (by decide)
      apply ih r (g.tail h l t (by decide))
      simp only [address,List.length_cons] at l ⊢
      omega
    constructor
    · intro e
      cases e with
      | more a q =>
        have y := (em _).mp a
        exact .cons y ((rest y).mp q)
    intro e
    cases e with
    | cons a q => exact .more ((em _).mpr a) ((rest a).mpr q)

end Rule30.Two.Six.Valve.Archive

import Rule30.CompassBellCrestFiveReturn

/-! An explicit periodic west, a finite start and blank east.
The five-state register regenerates forever on a moving ray. -/
namespace Rule30.HiddenTile.Difference.Pivot.Five.Stock

def make (p k : Nat) (h : 0<p) (f : Nat → Bool) (g : Nat → Bool) : Encoding where
  left := ⟨List.ofFn fun i : Fin p => f i.val,by rw [List.length_ofFn];exact h⟩
  right := ⟨[false],by decide⟩
  start _ := -13288
  data _ := List.ofFn fun i : Fin k => g i.val

theorem make_left (p k : Nat) (h : 0<p) (f g : Nat → Bool) (i : Int) (hi : i< -13288) :
    (make p k h f g).row [] i=f ((-13288-i-1).toNat%p) := by
  simp only [Encoding.row,make,if_pos hi,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]

theorem make_patch (p k : Nat) (h : 0<p) (f g : Nat → Bool) (i : Int) (lo : -13288≤i)
    (hi : i< -13288+↑k) : (make p k h f g).row [] i=g (i+13288).toNat := by
  simp only [Encoding.row,make,List.length_ofFn]
  rw [if_neg (by omega),dif_pos (by omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,show i-(-13288)=i+13288 by omega]

def code (b : Bool) (q : Q) := make 12238 13293 (by decide)
  (fun i => (stamp b).testBit (12237-i))
  (fun i => if i<13288 then (stamp b).testBit i else (word q).testBit (i-13288))

def seed (b : Bool) (q : Q) := (code b q).row []

theorem left (b : Bool) (q : Q) (i : Int) (hi : i< -13288) :
    seed b q i=(stamp b).testBit (12237-((-13288-i-1).toNat%12238)) := by
  unfold seed code
  rw [make_left _ _ _ _ _ _ hi]

theorem block (b : Bool) (q : Q) : Strip (seed b q) (0-13288) 13288 (stamp b) := by
  intro i hi
  unfold seed code
  rw [make_patch _ _ _ _ _ _ (by omega) (by omega)]
  simp only [show (0-13288+↑i+13288:Int).toNat=i by omega,if_pos hi]

theorem start (b : Bool) (q : Q) : Supply (seed b q) 0 b q := by
  refine ⟨?_,block b q,?_⟩
  · intro i hi
    unfold seed code
    rw [make_patch _ _ _ _ _ _ (by omega) (by omega)]
    simp only [if_neg (show ¬(0+↑i+13288:Int).toNat<13288 by omega),
      show (0+↑i+13288:Int).toNat-13288=i by omega]
  intro i hi
  by_cases l : i< -13288
  · rw [left _ _ _ l,left _ _ _ (by omega),
      show (-13288-(i-12238)-1).toNat%12238=(-13288-i-1).toNat%12238 by omega]
  have h := block b q (i+13288).toNat (by omega)
  rw [show 0-13288+↑(i+13288).toNat=i by omega] at h
  rw [h]
  by_cases e : i< -1050
  · rw [left _ _ _ (by omega),show 12237-((-13288-(i-12238)-1).toNat%12238)=(i+13288).toNat
      by omega]
  have f := (block b q (i+1050).toNat (by omega)).trans (overlap b _ (by omega))
  rwa [show 0-13288+↑(i+1050).toNat=i-12238 by omega,
    show 12238+(i+1050).toNat=(i+13288).toNat by omega] at f

def orbit (b : Bool) (q : Q) : Nat → Q
  | 0 => q
  | k+1 => move b (orbit b q k)

theorem Supply.forever {x : Row} {j : Int} {b : Bool} {q : Q} (p : Supply x j b q)
    (k : Nat) : Supply (run x (13*k)) (j-6*↑k) b (orbit b q k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,orbit] using p
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,show j-6*↑(k+1)=j-6*↑k-6 by omega]
    exact ih.next

theorem cycle (b : Bool) (q : Q) (k : Nat) : orbit b q (5*k)=q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,orbit,orbit,orbit,orbit,orbit,ih]
    cases b <;> cases q <;> rfl

theorem ordinary (b : Bool) (q : Q) (k : Nat) :
    let x := run (seed b q) (13*k)
    Strip x (-6*↑k-19) 19 (packet b) ∧ Strip x (-6*↑k) 5 (word (orbit b q k)) := by
  have p := (start b q).forever k
  rw [show 0-6*↑k= -6*↑k by omega] at p
  exact ⟨p.packet,p.1⟩

end Rule30.HiddenTile.Difference.Pivot.Five.Stock

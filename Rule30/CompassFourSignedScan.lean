import Rule30.CompassFourHandoff

/-!
The same serial access works on every signed input, including before
the fixed marker. A second, local test detects any nonzero value, with
first report governed by the largest power of two dividing that value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler

def slots (z : Int) := page (16*z)
def residue (z : Int) (w : Nat) := (z%↑(2^w:Nat)).toNat

theorem slots.zero : slots 0=base := by rw [slots,Int.mul_zero,page.zero]

theorem slots.pos (n : Nat) : slots n=group 0 n := by
  rw [slots,show 16*(n:Int)=↑(16*n:Nat) by omega,page.natural,group,
    show 512*(16*n)=interval 0*n by unfold interval;omega]

theorem slots.after (z : Int) (n : Nat) :
    frame (slots z) (interval 0*n)=slots (z+n) := by
  rw [slots,slots,show interval 0*n=512*(16*n) by unfold interval;omega,
    page.after,Int.mul_add,Int.ofNat_mul]
  rfl

private theorem undo_eq {x y : Row} (hx : East x) (hy : East y) (t : Nat) {r : Int}
    (h : ∀ j>r, frame x t j=frame y t j) : ∀ j>r, x j=y j := by
  by_cases e : x=y
  · exact fun j _ => congrFun e j
  obtain ⟨k,d⟩ := exists_rightmost (r:=53) e fun j hj =>
    (hx j (by omega)).trans (hy j (by omega)).symm
  have b : k≤r := Int.le_of_not_gt fun hk => (front d t).1 (h k hk)
  exact fun j hj => d.2 _ (by omega)

/-- All depths decode consistently on every integer input. -/
theorem slots.record (z : Int) (w : Nat) : Record (slots z) 0 w (residue z w) := by
  let m := (-z).toNat
  let a := 2^w*m
  let b := (z+a).toNat
  have hz : 0≤z+a := by
    have e : m≤a := Nat.le_mul_of_pos_left m (Nat.two_pow_pos _)
    unfold m at *
    omega
  have hb : (b:Int)=z+a := Int.toNat_of_nonneg hz
  have r : residue z w=b%2^w := by
    have e := Int.ofNat_emod b (2^w)
    rw [hb,show a=2^w*m from rfl,Int.ofNat_mul,Int.add_mul_emod_self_left] at e
    unfold residue
    omega
  apply undo_eq (x:=slots z) (y:=group 0 (residue z w)) (page.east _) (base.east.after _) (interval 0*a)
  rw [slots.after,← hb,slots.pos,group.add,r]
  intro j hj
  have g := preserve 0 (b%2^w) w (b/2^w) j hj
  rw [Nat.mod_add_div] at g
  exact g.trans (preserve 0 (b%2^w) w m j hj).symm

theorem slots.read (z : Int) (w n : Nat) :
    serial.compile 0 (collect (slots z) 0 (interval 0*n)) w=residue (z+n) w := by
  rw [collect.eq,slots.after]
  have p := (slots.record (z+n) w).phase serial
  have g : residue (z+n) w<2^w := by
    have h := Int.emod_lt (z+n) (b:=↑(2^w:Nat)) (by
      have := Nat.two_pow_pos w;omega)
    unfold residue
    omega
  rwa [Nat.mod_eq_of_lt g] at p

theorem slots.edge {z : Int} {i m : Nat} (h : z.natAbs=2^i*(2*m+1)) :
    Rightmost (slots z) base (ray i) := by
  have a := odd 0 0 i m
  rw [Nat.zero_add,Nat.zero_add,group.zero] at a
  rcases Int.natAbs_eq_iff.mp h with rfl|rfl
  · rwa [slots.pos]
  let t := interval 0*(2^i*(2*m+1))
  have b : frame (slots (-↑(2^i*(2*m+1):Nat))) t=base := by
    rw [show t=interval 0*(2^i*(2*m+1)) from rfl,slots.after,show -(↑(2^i*(2*m+1):Nat):Int)+↑(2^i*(2*m+1):Nat)=0 by omega,slots.zero]
  have e : Rightmost (frame (slots (-↑(2^i*(2*m+1):Nat))) t) (frame base t) (ray i) := by
    rw [b]
    exact ⟨Ne.symm a.1,fun _ hj => (a.2 _ hj).symm⟩
  have q := undo_eq (page.east _) base.east t e.2
  refine ⟨?_,q⟩
  intro u
  exact e.1 (same (a:=ray i) (fun j hj => by
    by_cases h : j=ray i
    · rw [h];exact u
    exact q j (by omega)) _ _ (by omega))

theorem slots.first {z : Int} {i m : Nat} (h : z.natAbs=2^i*(2*m+1)) :
    Screen.First (slots z) (distance i-10) := by
  have g := Screen.first (slots.edge h) (by have := distant i;omega)
  rwa [show Screen.time (ray i)=distance i-10 by unfold Screen.time distance;omega] at g

private theorem decompose (n : Nat) (h : n≠0) : ∃ i m, n=2^i*(2*m+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n/2,by omega⟩
    obtain ⟨i,m,g⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨i+1,m,by rw [Nat.pow_succ',Nat.mul_assoc,← g];omega⟩

theorem slots.detects (z : Int) : Screen.reports (slots z) ↔ z≠0 := by
  constructor
  · rintro ⟨t,g⟩ rfl
    rw [slots.zero] at g
    exact g (Screen.silent t)
  intro e
  obtain ⟨i,m,h⟩ := decompose z.natAbs (by omega)
  exact ⟨_,(slots.first h).1⟩

theorem aligned (z : Int) : rank (input 3 (4*z))=16*z := by
  rw [rank,input]
  change 8*(4*z/2)+(Counter.place 3 (decide (4*z%2=1)):Int)-4=16*z
  rw [show decide (4*z%2=1)=false by simp;omega,show Counter.place 3 false=4 by decide]
  omega

/-- The two tests and serial reader use the same physical row.
The fixed nine-site marker uses world coordinates. The nineteen-site
test and serial sampler use the starting controller as their origin. -/
theorem combined (z : Int) (t w : Nat) :
    let x := install (input 3 (4*z))
    let center := fun j => x (j+8192*z)
    (alarm.fires (run x t) ↔ 8192*z+t=0) ∧
    (Screen.reports center ↔ z≠0) ∧
    serial.compile 0 (collect center 0 0) w=residue z w := by
  simp only [install,aligned]
  have e : (fun j => world (16*z) (j+8192*z))=slots z := by
    funext j
    rw [world,show j+8192*z-512*(16*z)=j by omega]
    rfl
  rw [e,alarm.exact,slots.detects]
  have g := slots.read z w 0
  rw [Nat.mul_zero,Int.natCast_zero,Int.add_zero] at g
  exact ⟨by omega,Iff.rfl,g⟩

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
